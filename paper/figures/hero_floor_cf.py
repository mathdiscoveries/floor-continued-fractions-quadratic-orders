#!/usr/bin/env python3
"""Generate wide hero graphical abstract (aspect ~3.6:1, 300 DPI) for floor-cf."""

from __future__ import annotations

# Standard Library
from fractions import Fraction
from math import floor, sqrt
from pathlib import Path

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, Rectangle

OUT = Path(__file__).resolve().parent / 'hero_floor_cf.png'


def rect_step(d: int, s: Fraction, t: Fraction):
    x, y = s - floor(s), t - floor(t)
    if x == 0 and y == 0:
        return None
    nrm = x * x + d * y * y
    return x / nrm, -y / nrm


def obl_step(c: int, s: Fraction, t: Fraction):
    x, y = s - floor(s), t - floor(t)
    if x == 0 and y == 0:
        return None
    nrm = x * x - x * y + c * y * y
    return (x - y) / nrm, -y / nrm


def main() -> None:
    plt.rcParams.update({
        'font.family': 'DejaVu Sans',
        'mathtext.fontset': 'dejavusans',
        'axes.edgecolor': '#2C3E50',
        'axes.linewidth': 0.8,
    })

    fig, axes = plt.subplots(1, 3, figsize=(10.8, 3.0), dpi=300)
    fig.patch.set_facecolor('white')
    plt.subplots_adjust(left=0.062, right=0.985, top=0.82, bottom=0.17, wspace=0.24)

    navy = '#1B365D'
    teal = '#0F766E'
    amber = '#B45309'
    crimson = '#991B1B'
    slate = '#475569'
    tint = '#EFF6FF'

    # ------------------------------------------------------------------
    # Panel (a): Elliptic d = 1 disjoint 3-cycles inside cell [0,1)x[-1,0)
    # ------------------------------------------------------------------
    ax = axes[0]
    ax.set_facecolor('#FAFBFC')
    ax.add_patch(Rectangle((0, -1), 1, 1, facecolor=tint, edgecolor=navy, lw=1.0, ls='--', zorder=1))
    ax.axhline(-0.5, color='#CBD5E1', lw=0.7, ls=':', zorder=1)

    c1 = [(Fraction(3, 4), Fraction(-1, 2))]
    for _ in range(3):
        c1.append(rect_step(1, *c1[-1]))
    c2 = [(Fraction(2, 3), Fraction(-1, 2))]
    for _ in range(3):
        c2.append(rect_step(1, *c2[-1]))

    for cyc, col, lbl in [
        (c1, navy, r'3-cycle at $\frac{3}{4}-\frac{i}{2}$'),
        (c2, teal, r'3-cycle at $\frac{2}{3}-\frac{i}{2}$'),
    ]:
        xs = [float(p[0]) for p in cyc]
        ys = [float(p[1]) for p in cyc]
        ax.plot(xs, ys, '-', color=col, lw=1.6, zorder=3)
        ax.scatter(xs[:-1], ys[:-1], s=32, color=col, zorder=4, label=lbl)
        for i in range(3):
            mx = 0.55 * xs[i] + 0.45 * xs[i + 1]
            my = 0.55 * ys[i] + 0.45 * ys[i + 1]
            dx = xs[i + 1] - xs[i]
            dy = ys[i + 1] - ys[i]
            ax.annotate(
                '', xy=(mx + 0.04 * dx, my + 0.04 * dy), xytext=(mx, my),
                arrowprops=dict(arrowstyle='->', color=col, lw=1.2, mutation_scale=8),
                zorder=4,
            )

    ax.scatter([sqrt(3) / 2], [-0.5], s=42, marker='*', color=amber, zorder=5, label=r'elliptic center $z_+$')
    ax.set_xlim(0.50, 1.03)
    ax.set_ylim(-0.82, -0.18)
    ax.set_xlabel(r'$s = \mathrm{Re}(z)$', fontsize=8.5, color='#1E293B')
    ax.set_ylabel(r'$t = \mathrm{Im}(z)$', fontsize=8.5, color='#1E293B')
    ax.set_title(r'(a) Elliptic ($d=1$): disjoint 3-cycles', fontsize=9.2, fontweight='bold', color=navy, pad=6)
    ax.tick_params(labelsize=7.5)
    ax.legend(loc='upper left', fontsize=7.2, frameon=True, facecolor='white', framealpha=0.94, edgecolor='#CBD5E1')

    # ------------------------------------------------------------------
    # Panel (b): Parabolic (d=4) and Hyperbolic (d=5) trap convergence
    # ------------------------------------------------------------------
    ax = axes[1]
    ax.set_facecolor('#FAFBFC')
    # Hyperbolic trap strip [0,1) x [-1/2, 0) in (s, t)
    ax.add_patch(Rectangle((0, -0.5), 1, 0.5, facecolor='#ECFDF5', edgecolor=teal, lw=0.9, ls='--', zorder=1))

    # d=4 witness: z_n = (0, -(n+1)/(2(n+2))) -> (0, -1/2)
    p_pts = [(0.0, -(n + 1) / (2 * (n + 2))) for n in range(16)]
    ax.plot([p[0] for p in p_pts], [p[1] for p in p_pts], '-o', color=amber, ms=3.0, lw=1.3, zorder=3,
            label=r'$d=4$: $z_n = -\frac{n+1}{n+2}i \to -i$')

    # d=5 hyperbolic orbit starting at (4/5, -1/3)
    h_cur = (Fraction(4, 5), Fraction(-1, 3))
    h_pts = [h_cur]
    for _ in range(10):
        h_cur = rect_step(5, *h_cur)
        h_pts.append(h_cur)
    ax.plot([float(p[0]) for p in h_pts], [float(p[1]) for p in h_pts], '-s', color=teal, ms=3.0, lw=1.3, zorder=3,
            label=r'$d=5$: trap strip $\to z^*$')

    t_star = (sqrt(1.0) - sqrt(5.0)) / (2.0 * sqrt(5.0))
    ax.scatter([0.0], [-0.5], s=48, marker='D', color=amber, edgecolor='white', lw=0.6, zorder=5)
    ax.scatter([0.0], [t_star], s=55, marker='*', color=crimson, zorder=5,
               label=r'$z^*(5) = \frac{1-\sqrt{5}}{2}i$')

    ax.text(0.52, -0.07, r'hyperbolic trap $0\leq s<1,\,-1/2\leq t<0$', fontsize=7.0, color=teal, ha='center')
    ax.set_xlim(-0.07, 1.03)
    ax.set_ylim(-0.84, 0.05)
    ax.set_yticks([0.0, -0.25, -0.5])
    ax.set_xlabel(r'$s$ coordinate', fontsize=8.5, color='#1E293B')
    ax.set_ylabel(r'$t$ coordinate', fontsize=8.5, color='#1E293B')
    ax.set_title(r'(b) Parabolic ($d=4$) & hyperbolic ($d\geq 5$)', fontsize=9.2, fontweight='bold', color=navy, pad=6)
    ax.tick_params(labelsize=7.5)
    ax.legend(loc='lower center', bbox_to_anchor=(0.52, 0.02), fontsize=6.7, frameon=True, facecolor='white', framealpha=0.96, edgecolor='#CBD5E1', borderpad=0.28, labelspacing=0.20)

    # ------------------------------------------------------------------
    # Panel (c): Oblique threshold: Delta = -3, -7 terminate; Delta = -11 6-cycle
    # ------------------------------------------------------------------
    ax = axes[2]
    ax.set_facecolor('#FAFBFC')
    ax.add_patch(Rectangle((-1, -1), 2, 1, facecolor='#FFF7ED', edgecolor='#FDBA74', lw=0.7, zorder=1))
    ax.axvline(0, color='#94A3B8', lw=0.7, ls=':', zorder=1)

    z11 = [(Fraction(-1, 10), Fraction(-3, 5))]
    for _ in range(6):
        z11.append(obl_step(3, *z11[-1]))
    xs = [float(p[0]) for p in z11]
    ys = [float(p[1]) for p in z11]
    ax.plot(xs, ys, '-', color=crimson, lw=1.5, zorder=3, label=r'$\Delta=-11$: 6-cycle')
    ax.scatter(xs[:-1], ys[:-1], s=30, color=crimson, zorder=4)
    label_offsets = {
        0: (-0.125, -0.012),
        1: (0.048, 0.015),
        2: (0.058, -0.040),
        3: (-0.105, 0.040),
        4: (-0.125, 0.048),
        5: (0.048, -0.062),
    }
    for idx in range(6):
        off_x, off_y = label_offsets[idx]
        ax.text(xs[idx] + off_x, ys[idx] + off_y, f'$z_{idx}$', fontsize=8.2, color=crimson, fontweight='bold')

    # Add crisp summary badge for Delta = -3, -7
    box = FancyBboxPatch((-0.42, -0.26), 1.08, 0.19, boxstyle='round,pad=0.02',
                         facecolor='#ECFDF5', edgecolor=teal, lw=0.9, zorder=5)
    ax.add_patch(box)
    ax.text(0.12, -0.165, r'$\Delta=-3,-7$: 100% termination (all $z\in\mathbb{Q}(\tau)$)',
            fontsize=7.0, color='#065F46', ha='center', va='center', fontweight='bold', zorder=6)

    ax.set_xlim(-0.48, 0.72)
    ax.set_ylim(-0.76, -0.02)
    ax.set_xlabel(r'$s$ in oblique basis $(1,\tau)$', fontsize=8.5, color='#1E293B')
    ax.set_ylabel(r'$t$ in oblique basis $(1,\tau)$', fontsize=8.5, color='#1E293B')
    ax.set_title(r'(c) Oblique threshold: $\Delta=-7$ sharp vs. $-11$', fontsize=9.2, fontweight='bold', color=navy, pad=6)
    ax.tick_params(labelsize=7.5)
    ax.legend(loc='lower left', fontsize=7.2, frameon=True, facecolor='white', framealpha=0.94, edgecolor='#CBD5E1')

    fig.suptitle(
        r'Coordinate-Floor Continued Fractions $z \mapsto 1/(z - \lfloor z \rfloor)$ over Imaginary Quadratic Orders',
        fontsize=10.5, fontweight='bold', color='#0F172A', y=0.965,
    )
    fig.savefig(OUT, dpi=300)
    print(f'Wrote {OUT}')


if __name__ == '__main__':
    main()

#!/usr/bin/env python3
"""Generate Figure 1: proof architecture and Delta = -7 affine branch map (300 DPI)."""

from __future__ import annotations

# Standard Library
from fractions import Fraction
from math import floor
from pathlib import Path

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, Polygon

OUT = Path(__file__).resolve().parent / 'descent_architecture.png'


def obl_d7_branch_d(k: int, a: int, x: float, y: float) -> float:
    return (
        -(a * a + a * k + 2 * k * k)
        + 2 * k
        - (2 * a + k) * x
        + (a + 4 * k - 4) * y
        - max(x - y, 0.0)
        + max(a + x, 0.0)
    )


def main() -> None:
    plt.rcParams.update({
        'font.family': 'DejaVu Sans',
        'mathtext.fontset': 'dejavusans',
    })
    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(10.2, 3.65), dpi=300,
        gridspec_kw={'width_ratios': [1.38, 1.0]},
    )
    fig.patch.set_facecolor('white')
    plt.subplots_adjust(left=0.025, right=0.975, top=0.88, bottom=0.16, wspace=0.15)

    navy = '#1B365D'
    teal = '#0F766E'
    amber = '#B45309'
    crimson = '#991B1B'

    # ------------------------------------------------------------------
    # Panel (a): Proof chain for rectangular Z[sqrt(-d)] and oblique Z[tau]
    # ------------------------------------------------------------------
    ax1.axis('off')
    ax1.set_xlim(0, 10)
    ax1.set_ylim(0, 6.8)

    def box(x, y, w, h, title, body, fc, ec, tc='#0F172A', title_pad=0.12, body_top_gap=0.52):
        p = FancyBboxPatch((x, y), w, h, boxstyle='round,pad=0.10',
                           facecolor=fc, edgecolor=ec, lw=1.1)
        ax1.add_patch(p)
        ax1.text(x + w / 2, y + h - title_pad, title, ha='center', va='top',
                 fontsize=7.6, fontweight='bold', color=ec)
        ax1.text(x + w / 2, y + (h - body_top_gap) / 2, body, ha='center', va='center',
                 fontsize=6.7, color=tc, linespacing=1.38)

    box(0.2, 5.25, 9.6, 1.30,
        'Uncancelled Integral Pair Recurrence (Section 2)',
        r'$(A_0,B_0)\in\mathcal{O}^2$, $(A_{n+1},B_{n+1})=(B_n, A_n - g_n B_n)$, $H_n = |B_n|^2 \in \mathbb{Z}_{>0}$'
        '\n'
        r'Integrality: $H_n, H_n s_n, H_n t_n, H_n |z_n|^2 \in \mathbb{Z}$ (all rectangular and oblique orders)',
        '#EFF6FF', navy, title_pad=0.14, body_top_gap=0.45)

    box(0.2, 2.80, 4.55, 1.95,
        r'Rectangular Descent ($\mathbb{Z}[\sqrt{-d}],\,d\geq 1$)',
        r'1. $J_n = H_n s_n \downarrow \;\Rightarrow\; 0 \leq s_n < 1$ eventually' '\n'
        r'2. On suffix, $E_n = H_n(|z_n|^2+1+dt_n)$:' '\n'
        r'   $\Delta E = H_n d(k-1)(2t+k) < 0$ ($k\geq 2$)' '\n'
        r'3. Constant tail digit $-\sqrt{-d}$ forever',
        '#F0FDFA', teal, title_pad=0.12, body_top_gap=0.52)

    box(5.25, 2.80, 4.55, 1.95,
        r'Oblique Descent ($\Delta = -3, -7, -11$)',
        r'$\Delta=-3$: $x^2-xy+y^2 < 1 \Rightarrow H_n \downarrow$ strictly' '\n'
        r'$\Delta=-7$: $P_n=H_n(1+N+2t-\max(s,0))\geq (3/7)H_n$' '\n'
        r'   7 affine branches $\Rightarrow$ universal stop' '\n'
        r'$\Delta=-11$: 6-cycle at $(-1-6\tau)/10$',
        '#FFFBEB', amber, title_pad=0.12, body_top_gap=0.52)

    box(0.2, 0.25, 2.95, 2.00,
        r'Elliptic ($d=1,2,3$)',
        r'$M_d(z)=1/(z+\sqrt{-d})$' '\n'
        r'Periods $3, 4, 6$' '\n'
        r'($d=3$: fixed $(1-\sqrt{-3})/2$)' '\n'
        r'$\infty$ disjoint rational cycles',
        '#EFF6FF', navy, title_pad=0.12, body_top_gap=0.48)

    box(3.52, 0.25, 2.95, 2.00,
        r'Parabolic ($d=4$)',
        r'$u = 1/(z+i) \mapsto u-i$' '\n'
        r'Invariant half-strip' '\n'
        r'$\mathrm{Re}\,u\geq 0,\,\mathrm{Im}\,u<-1$' '\n'
        r'$z_{K+n}\to -i$; witness $-i/2$',
        '#FFF7ED', amber, title_pad=0.12, body_top_gap=0.48)

    box(6.85, 0.25, 2.95, 2.00,
        r'Hyperbolic ($d\geq 5$)',
        r'Trap $0\leq s<1,\,-1/2\leq t<0$' '\n'
        r'No fixed pt in $\mathbb{Q}(\sqrt{-d})$' '\n'
        r'All tail states distinct' '\n'
        r'$z_n \to i(\sqrt{d-4}-\sqrt{d})/2$',
        '#F0FDFA', teal, title_pad=0.12, body_top_gap=0.48)

    arrow_kw = dict(arrowstyle='->', color='#334155', lw=1.2, mutation_scale=10)
    ax1.annotate('', xy=(2.5, 4.82), xytext=(3.6, 5.20), arrowprops=arrow_kw)
    ax1.annotate('', xy=(7.5, 4.82), xytext=(6.4, 5.20), arrowprops=arrow_kw)
    ax1.annotate('', xy=(1.65, 2.32), xytext=(2.0, 2.74), arrowprops=arrow_kw)
    ax1.annotate('', xy=(4.95, 2.32), xytext=(2.7, 2.74), arrowprops=arrow_kw)
    ax1.annotate('', xy=(8.1, 2.32), xytext=(3.4, 2.74), arrowprops=arrow_kw)

    ax1.set_title('(a) Proof architecture: 7 main theorems, 7 propositions & 1 lemma',
                  fontsize=8.9, fontweight='bold', color=navy, pad=6)

    # ------------------------------------------------------------------
    # Panel (b): Oblique Delta = -7 triangle geometry on [0,1)^2
    # ------------------------------------------------------------------
    ax2.set_facecolor('#FAFBFC')
    t1 = Polygon([(0, 0), (0, 1), (1, 1)], closed=True, facecolor='#DBEAFE', edgecolor=navy, lw=1.1)
    t2 = Polygon([(0, 0), (1, 0), (1, 1)], closed=True, facecolor='#FEF3C7', edgecolor=amber, lw=1.1)
    ax2.add_patch(t1)
    ax2.add_patch(t2)
    ax2.plot([0, 1], [0, 1], color='#1E293B', lw=1.5, ls='-')
    # Forbidden boundary y = 1 and x = 1 dashed
    ax2.plot([0, 1], [1, 1], color=crimson, lw=1.8, ls='--', label='excluded floor edge ($y=1$ or $x=1$)')
    ax2.plot([1, 1], [0, 1], color=crimson, lw=1.8, ls='--')
    # Highlight contradiction zone y >= 1/2 inside T1 (x <= y)
    contra = Polygon([(0, 0.5), (0.5, 0.5), (1, 1), (0, 1)], closed=True,
                     facecolor='#991B1B', alpha=0.16, edgecolor=crimson, lw=0.9, ls=':',
                     label=r'$(k,a)=(1,0)$ tail forces $x\leq y,\,y\geq 1/2$')
    ax2.add_patch(contra)

    ax2.text(0.50, 1.075, 'on the stabilized equality tail ($D_n = 0$ for all $n \\geq M$)',
             fontsize=6.5, color='#334155', ha='center', va='center', style='italic')
    ax2.text(0.28, 0.78, r'$T_1: 0\leq x\leq y < 1$' '\n' r'$(k,a)=(1,0)$: $D=0$' '\n' r'$0 < y \leq N \leq 2y^2 \Rightarrow y\geq 1/2$' '\n' r'$\Rightarrow x_{\mathrm{prev}} \geq 1$',
             fontsize=6.4, color=navy, ha='center', va='center', fontweight='bold')
    ax2.text(0.66, 0.34, r'$T_2: 0\leq y\leq x < 1$' '\n' r'$(k,a)=(1,-1)$: $D=0$' '\n' r'$\Rightarrow s^\prime = (x-y)/N \geq 0$' '\n' r'$\Rightarrow$ next step $(1,0)$',
             fontsize=6.6, color='#92400E', ha='center', va='center', fontweight='bold')

    for cx, cy, lbl, dx, dy in [
        (0, 0, '(0,0)', 0.06, 0.015),
        (1, 0, '(1,0)', -0.15, 0.03),
        (0, 1, '(0,1)', 0.03, -0.07),
        (1, 1, '(1,1)', -0.15, -0.07),
    ]:
        ax2.scatter([cx], [cy], s=28, color='#0F172A', zorder=5)
        ax2.text(cx + dx, cy + dy, lbl, fontsize=7.0, color='#0F172A')

    ax2.set_xlim(-0.08, 1.08)
    ax2.set_ylim(-0.36, 1.15)
    ax2.set_yticks([0.0, 0.2, 0.4, 0.6, 0.8, 1.0])
    ax2.set_xlabel(r'fractional coordinate $x = s - \lfloor s \rfloor$', fontsize=8.1, color='#1E293B')
    ax2.set_ylabel(r'fractional coordinate $y = t - \lfloor t \rfloor$', fontsize=8.1, color='#1E293B')
    ax2.set_title(r'(b) $\Delta=-7$: two equality cases among 7 branches',
                  fontsize=8.8, fontweight='bold', color=navy, pad=6)
    ax2.tick_params(labelsize=7.5)
    ax2.legend(loc='lower center', bbox_to_anchor=(0.5, 0.03), fontsize=6.3, frameon=True, facecolor='white', framealpha=0.96, edgecolor='#CBD5E1', borderpad=0.35)

    fig.savefig(OUT, dpi=300)
    print(f'Wrote {OUT}')


if __name__ == '__main__':
    main()

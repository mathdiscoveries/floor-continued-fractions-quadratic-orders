#!/usr/bin/env python3
"""Hermetic exact computation for floor continued fractions over imaginary quadratic orders.

Computes from first principles (exact integer and rational arithmetic via
`fractions.Fraction`, zero floating-point) all orbit traces, grid censuses,
potential-descent checks, affine-triangle vertex values, and witness tables
emitted to `numbers.json` via `ouropen_emit.Emitter`.  No manuscript or
metadata file is read.
"""

from __future__ import annotations

# Standard Library
from fractions import Fraction
from math import floor, gcd
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

# First Party
from ouropen_emit import Emitter  # noqa: E402

GRID_D_MAX = 8
GRID_DEN = 12
OBLIQUE_GRID_DEN = 12
PARABOLIC_CHECK_N = 20
MAX_STEPS = 400


# ---------------------------------------------------------------------------
# Rectangular basis (1, sqrt(-d)), d >= 1
# ---------------------------------------------------------------------------
def rect_floor(s: Fraction, t: Fraction) -> tuple[int, int]:
    return floor(s), floor(t)


def rect_frac(s: Fraction, t: Fraction) -> tuple[Fraction, Fraction]:
    fs, ft = rect_floor(s, t)
    return s - fs, t - ft


def rect_norm(d: int, s: Fraction, t: Fraction) -> Fraction:
    return s * s + d * t * t


def rect_inv(d: int, s: Fraction, t: Fraction) -> tuple[Fraction, Fraction]:
    nrm = rect_norm(d, s, t)
    return s / nrm, -t / nrm


def rect_step(
    d: int, s: Fraction, t: Fraction
) -> tuple[Fraction, Fraction] | None:
    x, y = rect_frac(s, t)
    if x == 0 and y == 0:
        return None
    return rect_inv(d, x, y)


def rect_pair_init(
    s: Fraction, t: Fraction
) -> tuple[tuple[int, int], tuple[int, int]]:
    q = s.denominator * t.denominator
    a0 = s.numerator * t.denominator
    a1 = t.numerator * s.denominator
    return (a0, a1), (q, 0)


def rect_pair_step(
    d: int,
    a: tuple[int, int],
    b: tuple[int, int],
    fs: int,
    ft: int,
) -> tuple[tuple[int, int], tuple[int, int]]:
    # (A', B') = (B, A - (fs + ft * tau) * B), tau^2 = -d
    gb0 = fs * b[0] - d * ft * b[1]
    gb1 = fs * b[1] + ft * b[0]
    return b, (a[0] - gb0, a[1] - gb1)


def rect_int_norm(d: int, u: tuple[int, int]) -> int:
    return u[0] * u[0] + d * u[1] * u[1]


def parabolic_point(us: Fraction, ut: Fraction) -> tuple[Fraction, Fraction]:
    nrm = rect_norm(4, us, ut)
    return us / nrm, Fraction(-1, 2) - ut / nrm


def frac_tex(q: Fraction) -> str:
    if q.denominator == 1:
        return str(q.numerator)
    if q.numerator < 0:
        return f'-\\tfrac{{{-q.numerator}}}{{{q.denominator}}}'
    return f'\\tfrac{{{q.numerator}}}{{{q.denominator}}}'


def rect_pair_plain(s: Fraction, t: Fraction) -> str:
    return f'({s}, {t})'


def rect_pair_tex(s: Fraction, t: Fraction) -> str:
    return f'({frac_tex(s)}, {frac_tex(t)})'


def classify_rect_orbit(
    d: int, s0: Fraction, t0: Fraction
) -> tuple[str, int, bool]:
    """Classify rectangular orbit and verify J, E descent identities."""
    s, t = s0, t0
    a, b = rect_pair_init(s0, t0)
    identities_ok = True
    prev_j: int | None = None
    in_zero_s = False
    prev_e: int | None = None

    for step in range(MAX_STEPS):
        h = rect_int_norm(d, b)
        j_val = h * s
        identities_ok &= j_val.denominator == 1
        ht_val = h * t
        identities_ok &= ht_val.denominator == 1
        norm_a = rect_int_norm(d, a)
        identities_ok &= h * rect_norm(d, s, t) == norm_a
        e_val = norm_a + h + d * int(ht_val)

        if step >= 1:
            identities_ok &= s >= 0 and t <= 0
            j_int = int(j_val)
            if prev_j is not None:
                identities_ok &= j_int <= prev_j
            prev_j = j_int

        fs, ft = rect_floor(s, t)
        if step >= 1 and fs == 0 and t < 0:
            if not in_zero_s:
                in_zero_s = True
                prev_e = e_val
        elif step >= 1 and fs > 0:
            in_zero_s = False
            prev_e = None

        nxt = rect_step(d, s, t)
        if nxt is None:
            return 'terminates', step + 1, identities_ok

        # Check E identity when fs == 0 and step >= 1
        a_next, b_next = rect_pair_step(d, a, b, fs, ft)
        if step >= 1 and fs == 0 and t < 0:
            k = -ft
            h_next = rect_int_norm(d, b_next)
            ht_next = h_next * nxt[1]
            e_next = rect_int_norm(d, a_next) + h_next + d * int(ht_next)
            rhs = h * d * (k - 1) * (2 * t + k)
            identities_ok &= (e_next - e_val == rhs)
            if k == 1:
                identities_ok &= (e_next == e_val)
            else:
                identities_ok &= (e_next < e_val)

        # Check absorbing tail regimes
        if d in (1, 2, 3) and fs == 0 and ft == -1:
            if d == 3 and s == Fraction(1, 2) and t == Fraction(-1, 2):
                return 'fixed', step, identities_ok
            per = {1: 3, 2: 4, 3: 6}[d]
            cur = (s, t)
            ok_cycle = True
            seen = []
            for _ in range(per):
                if rect_floor(*cur) != (0, -1):
                    ok_cycle = False
                    break
                seen.append(cur)
                nxt_c = rect_step(d, *cur)
                if nxt_c is None:
                    ok_cycle = False
                    break
                cur = nxt_c
            if ok_cycle and cur == (s, t) and len(set(seen)) == per:
                return f'cycle_{per}', step, identities_ok

        if d == 4 and fs == 0 and ft == -1:
            if s == 0 and t == Fraction(-1, 2):
                return 'parabolic_fixed', step, identities_ok
            # u = 1 / (z + i) in (1, 2i) basis: z + i = (s, t + 1/2)
            zs, zt = s, t + Fraction(1, 2)
            if not (zs == 0 and zt == 0):
                us, ut = rect_inv(4, zs, zt)
                if us >= 0 and ut < Fraction(-1, 2):
                    return 'parabolic_strip', step, identities_ok

        if d >= 5 and 0 <= s < 1 and Fraction(-1, 2) <= t < 0:
            return 'hyperbolic_strip', step, identities_ok

        s, t = nxt
        a, b = a_next, b_next

    return 'unresolved', MAX_STEPS, identities_ok


# ---------------------------------------------------------------------------
# Oblique basis (1, tau), tau = (-1 + sqrt(-(4c - 1))) / 2, tau^2 = -tau - c
# ---------------------------------------------------------------------------
def obl_norm(c: int, s: Fraction, t: Fraction) -> Fraction:
    return s * s - s * t + c * t * t


def obl_inv(c: int, s: Fraction, t: Fraction) -> tuple[Fraction, Fraction]:
    nrm = obl_norm(c, s, t)
    return (s - t) / nrm, -t / nrm


def obl_step(
    c: int, s: Fraction, t: Fraction
) -> tuple[Fraction, Fraction] | None:
    x, y = rect_frac(s, t)
    if x == 0 and y == 0:
        return None
    return obl_inv(c, x, y)


def obl_pair_init(
    s: Fraction, t: Fraction
) -> tuple[tuple[int, int], tuple[int, int]]:
    q = s.denominator * t.denominator
    return (s.numerator * t.denominator, t.numerator * s.denominator), (q, 0)


def obl_pair_step(
    c: int,
    a: tuple[int, int],
    b: tuple[int, int],
    fs: int,
    ft: int,
) -> tuple[tuple[int, int], tuple[int, int]]:
    # tau^2 = -tau - c
    gb0 = fs * b[0] - c * ft * b[1]
    gb1 = fs * b[1] + ft * b[0] - ft * b[1]
    return b, (a[0] - gb0, a[1] - gb1)


def obl_int_norm(c: int, u: tuple[int, int]) -> int:
    return u[0] * u[0] - u[0] * u[1] + c * u[1] * u[1]


def obl_d7_branch_d(k: int, a: int, x: Fraction, y: Fraction) -> Fraction:
    return (
        -(a * a + a * k + 2 * k * k)
        + 2 * k
        - (2 * a + k) * x
        + (a + 4 * k - 4) * y
        - max(x - y, Fraction(0))
        + max(a + x, Fraction(0))
    )


def main() -> None:
    e = Emitter()

    # ------------------------------------------------------------------
    # 1. Explicit elliptic disjoint cycles (Theorem rect_elliptic_infinitely_many_disjoint_cycles)
    # ------------------------------------------------------------------
    c1a = [Fraction(3, 4), Fraction(-1, 2)]
    tr1a = [tuple(c1a)]
    for _ in range(3):
        nxt = rect_step(1, *tr1a[-1])
        if nxt is None:
            raise RuntimeError('d=1 cycle 1 terminated unexpectedly')
        tr1a.append(nxt)
    e.check(
        'd1_cycle_a_exact',
        tr1a[1] == (Fraction(12, 13), Fraction(-8, 13))
        and tr1a[2] == (Fraction(12, 13), Fraction(-5, 13))
        and tr1a[3] == tr1a[0],
    )
    e.emit('d1_c1_z0', rect_pair_plain(*tr1a[0]), tex=rect_pair_tex(*tr1a[0]), note='d=1 cycle 1 start')
    e.emit('d1_c1_z1', rect_pair_plain(*tr1a[1]), tex=rect_pair_tex(*tr1a[1]), note='d=1 cycle 1 step 1')
    e.emit('d1_c1_z2', rect_pair_plain(*tr1a[2]), tex=rect_pair_tex(*tr1a[2]), note='d=1 cycle 1 step 2')

    tr1b = [(Fraction(2, 3), Fraction(-1, 2))]
    for _ in range(3):
        nxt = rect_step(1, *tr1b[-1])
        if nxt is None:
            raise RuntimeError('d=1 cycle 2 terminated unexpectedly')
        tr1b.append(nxt)
    e.check(
        'd1_cycle_b_exact',
        tr1b[1] == (Fraction(24, 25), Fraction(-18, 25))
        and tr1b[2] == (Fraction(24, 25), Fraction(-7, 25))
        and tr1b[3] == tr1b[0],
    )
    e.check('d1_cycles_disjoint', set(tr1a[:3]).isdisjoint(set(tr1b[:3])))
    e.emit('d1_c2_z0', rect_pair_plain(*tr1b[0]), tex=rect_pair_tex(*tr1b[0]), note='d=1 cycle 2 start')
    e.emit('d1_c2_z1', rect_pair_plain(*tr1b[1]), tex=rect_pair_tex(*tr1b[1]), note='d=1 cycle 2 step 1')
    e.emit('d1_c2_z2', rect_pair_plain(*tr1b[2]), tex=rect_pair_tex(*tr1b[2]), note='d=1 cycle 2 step 2')

    # Check 1-parameter families on rational samples inside each open interval
    fam_checks = 0
    fam_ok = True
    for d_fam, lo, hi, per in [
        (1, Fraction(1, 2), Fraction(3, 4), 3),
        (2, Fraction(3, 4), Fraction(1, 1), 4),
        (3, Fraction(1, 2), Fraction(1, 1), 6),
    ]:
        samples = sorted({
            Fraction(p, q)
            for q in range(2, 17)
            for p in range(1, q)
            if lo < Fraction(p, q) < hi
        })
        orbits = []
        for s_val in samples:
            cur = (s_val, Fraction(-1, 2))
            pts = []
            for _ in range(per):
                if rect_floor(*cur) != (0, -1):
                    fam_ok = False
                    raise RuntimeError(f'unexpected floor {rect_floor(*cur)} for d={d_fam}')
                pts.append(cur)
                nxt = rect_step(d_fam, *cur)
                if nxt is None:
                    fam_ok = False
                    raise RuntimeError(f'unexpected termination for d={d_fam}, s={s_val}')
                cur = nxt
            if cur != (s_val, Fraction(-1, 2)) or len(set(pts)) != per:
                fam_ok = False
                raise RuntimeError(f'cycle mismatch for d={d_fam}, s={s_val}')
            orbits.append(set(pts))
            fam_checks += 1
        # Pairwise disjoint
        all_union = set().union(*orbits)
        if len(all_union) != per * len(orbits):
            fam_ok = False
            raise RuntimeError(f'overlapping cycles for d={d_fam}')
    e.check('elliptic_families_disjoint', fam_checks > 0 and fam_ok)
    e.emit('elliptic_fam_samples', fam_checks, note='Disjoint rational cycles checked in elliptic families')

    # ------------------------------------------------------------------
    # 2. Parabolic linear-denominator witness (d = 4, z_0 = -i/2 = (0, -1/4))
    # ------------------------------------------------------------------
    cur_p = (Fraction(0), Fraction(-1, 4))
    p_ok = True
    for n in range(PARABOLIC_CHECK_N + 1):
        expected_t = Fraction(-(n + 1), 2 * (n + 2))
        p_ok &= (cur_p == (Fraction(0), expected_t))
        p_ok &= (expected_t.denominator <= 2 * (n + 2))
        if n < PARABOLIC_CHECK_N:
            nxt = rect_step(4, *cur_p)
            if nxt is None:
                raise RuntimeError(f'parabolic witness terminated at step {n}')
            cur_p = nxt
    e.check('parabolic_linear_denom_exact', p_ok)
    e.emit('parabolic_check_n', PARABOLIC_CHECK_N, note='input_param: parabolic witness steps checked')
    e.emit('parabolic_z_n_den', cur_p[1].denominator, note='Reduced denominator of z_20 on parabolic witness')

    # ------------------------------------------------------------------
    # 3. Exhaustive non-redundant rectangular grid census on [0, 1) x [-1, 0) for d = 1..8
    # ------------------------------------------------------------------
    pts_grid = [
        (Fraction(a, GRID_DEN), Fraction(b, GRID_DEN))
        for a in range(GRID_DEN)
        for b in range(-GRID_DEN, 0)
    ]
    e.emit('grid_d_max', GRID_D_MAX, note='input_param: maximum rectangular d in grid census')
    e.emit('grid_den', GRID_DEN, note='input_param: denominator in rectangular grid census')
    e.emit('grid_points_per_d', len(pts_grid), note='Rational grid points tested per d')

    rect_rows: list[str] = []
    total_rect_orbits = 0
    total_rect_term = 0
    total_rect_inf = 0
    all_rect_ok = True
    for d in range(1, GRID_D_MAX + 1):
        counts: dict[str, int] = {}
        max_entry = 0
        for s0, t0 in pts_grid:
            kind, steps, id_ok = classify_rect_orbit(d, s0, t0)
            all_rect_ok &= id_ok and (kind != 'unresolved')
            counts[kind] = counts.get(kind, 0) + 1
            if steps > max_entry:
                max_entry = steps
        n_term = counts.get('terminates', 0)
        n_inf = len(pts_grid) - n_term
        total_rect_orbits += len(pts_grid)
        total_rect_term += n_term
        total_rect_inf += n_inf
        if d == 1:
            regime, ending = 'Elliptic', '3-cycles'
        elif d == 2:
            regime, ending = 'Elliptic', '4-cycles'
        elif d == 3:
            regime, ending = 'Elliptic', '6-cycles / fixed'
        elif d == 4:
            regime, ending = 'Parabolic', '$-i$ / half-strip'
        else:
            regime, ending = 'Hyperbolic', 'trap strip $\\to z^*$'
        rect_rows.append(
            f'${d}$ & {regime} & ${n_term}$ & ${n_inf}$ & ${max_entry}$ & {ending}'
        )
    e.check('rect_grid_all_classified', all_rect_ok)
    e.emit('rect_total_orbits', total_rect_orbits, note='Total rectangular orbits verified across d=1..8')
    e.emit('rect_total_term', total_rect_term, note='Terminating rectangular orbits in grid census')
    e.emit('rect_total_inf', total_rect_inf, note='Infinite-tail rectangular orbits in grid census')
    e.emit_table('rect_summary_table', ' \\\\\n'.join(rect_rows) + ' \\\\')

    # Concrete descent trace showing E dropping from positive to negative at d = 5
    z_tr = (Fraction(0), Fraction(-6, 7))
    a_tr, b_tr = rect_pair_init(*z_tr)
    trace_steps = []
    for st in range(12):
        h = rect_int_norm(5, b_tr)
        j_int = int(h * z_tr[0])
        e_int = rect_int_norm(5, a_tr) + h + 5 * int(h * z_tr[1])
        fl = rect_floor(*z_tr)
        trace_steps.append((st, z_tr, fl, h, j_int, e_int))
        nxt = rect_step(5, *z_tr)
        if nxt is None:
            break
        a_tr, b_tr = rect_pair_step(5, a_tr, b_tr, *fl)
        z_tr = nxt
        if st >= 2 and fl == (0, -1) and e_int < 0:
            break
    e.check(
        'descent_trace_enters_tail',
        len(trace_steps) >= 3
        and trace_steps[1][5] > 0
        and trace_steps[-1][2] == (0, -1)
        and trace_steps[-1][5] < 0,
    )
    e.emit('trace_z0', rect_pair_plain(*trace_steps[0][1]), tex=rect_pair_tex(*trace_steps[0][1]), note='d=5 descent trace starting point')
    e.emit('trace_init_h', trace_steps[0][3], note='Initial height H_0 of descent trace')
    e.emit('trace_init_e', trace_steps[0][5], note='Initial vertical energy E_0 of descent trace')
    e.emit('trace_entry_step', len(trace_steps) - 1, note='Step crossing E_n < 0 into constant-digit trap')
    e.emit('trace_entry_e', trace_steps[-1][5], note='Negative locked energy E_n in descent trace')

    # ------------------------------------------------------------------
    # 4. Oblique Delta = -7 seven-branch affine vertex table
    # ------------------------------------------------------------------
    branches = [(1, -1), (1, 0), (1, 1), (2, -2), (2, -1), (2, 0), (2, 1)]
    corners = [
        (Fraction(0), Fraction(0)),
        (Fraction(1), Fraction(0)),
        (Fraction(0), Fraction(1)),
        (Fraction(1), Fraction(1)),
    ]
    branch_rows: list[str] = []
    all_nonpos = True
    strict_outside_two = True
    for k, a_val in branches:
        vals = [obl_d7_branch_d(k, a_val, cx, cy) for cx, cy in corners]
        if not all(v.denominator == 1 for v in vals):
            raise RuntimeError(f'non-integral branch corner value for {(k, a_val)}')
        ints = [int(v) for v in vals]
        all_nonpos &= all(v <= 0 for v in ints)
        if (k, a_val) not in ((1, -1), (1, 0)):
            # Only corners with y = 1 (indices 2, 3) may vanish
            strict_outside_two &= (ints[0] < 0 and ints[1] < 0)
        branch_rows.append(
            f'${k}$ & ${a_val}$ & ${ints[0]}$ & ${ints[1]}$ & ${ints[2]}$ & ${ints[3]}$'
        )
    e.check('oblique_d7_all_28_vertices_nonpos', all_nonpos)
    e.check('oblique_d7_strict_five_branches', strict_outside_two)
    e.emit('oblique_branch_count', len(branches), note='Seven residual affine branches for Delta = -7')
    e.emit('oblique_vertex_count', 4 * len(branches), note='Corner evaluations across the 7 branches')
    e.emit_table('oblique_branches_table', ' \\\\\n'.join(branch_rows) + ' \\\\')

    # ------------------------------------------------------------------
    # 5. Non-redundant oblique grid census on [0, 1) x [-1, 0) for c = 1 (Delta = -3) and c = 2 (Delta = -7)
    # ------------------------------------------------------------------
    obl_pts = [
        (Fraction(a, OBLIQUE_GRID_DEN), Fraction(b, OBLIQUE_GRID_DEN))
        for a in range(OBLIQUE_GRID_DEN)
        for b in range(-OBLIQUE_GRID_DEN, 0)
    ]
    e.emit('oblique_grid_den', OBLIQUE_GRID_DEN, note='input_param: denominator in oblique grid census')
    e.emit('oblique_grid_points', len(obl_pts), note='Points tested in each oblique order c = 1, 2')

    # c = 1 (Delta = -3)
    c1_max_steps = 0
    c1_ok = True
    for s0, t0 in obl_pts:
        s, t = s0, t0
        a_p, b_p = obl_pair_init(s0, t0)
        term = False
        for st in range(MAX_STEPS):
            h = obl_int_norm(1, b_p)
            fl = rect_floor(s, t)
            nxt = obl_step(1, s, t)
            if nxt is None:
                term = True
                if st + 1 > c1_max_steps:
                    c1_max_steps = st + 1
                break
            a_p, b_p = obl_pair_step(1, a_p, b_p, *fl)
            h_next = obl_int_norm(1, b_p)
            c1_ok &= (h_next < h)
            s, t = nxt
        c1_ok &= term
    e.check('oblique_d3_all_terminate_strict_norm', c1_ok)
    e.emit('oblique_d3_max_steps', c1_max_steps, note='Max steps to termination on Delta = -3 grid')

    # c = 2 (Delta = -7)
    c2_max_steps = 0
    c2_ok = True
    norm_increase_steps = 0
    for s0, t0 in obl_pts:
        s, t = s0, t0
        a_p, b_p = obl_pair_init(s0, t0)
        prev_p: int | None = None
        term = False
        for st in range(MAX_STEPS):
            h = obl_int_norm(2, b_p)
            p_val = h * (1 + obl_norm(2, s, t) + 2 * t - max(s, Fraction(0)))
            c2_ok &= (p_val.denominator == 1 and p_val > 0)
            p_int = int(p_val)
            if st >= 1 and prev_p is not None:
                c2_ok &= (p_int <= prev_p)
            prev_p = p_int
            fl = rect_floor(s, t)
            nxt = obl_step(2, s, t)
            if nxt is None:
                term = True
                if st + 1 > c2_max_steps:
                    c2_max_steps = st + 1
                break
            a_p, b_p = obl_pair_step(2, a_p, b_p, *fl)
            h_next = obl_int_norm(2, b_p)
            if h_next > h:
                norm_increase_steps += 1
            s, t = nxt
        c2_ok &= term
    e.check('oblique_d7_all_terminate_potential_p', c2_ok)
    e.check('oblique_d7_has_norm_increases', norm_increase_steps > 0)
    e.emit('oblique_d7_max_steps', c2_max_steps, note='Max steps to termination on Delta = -7 grid')
    e.emit('oblique_d7_norm_inc', norm_increase_steps, note='Observed steps with H_next > H on Delta = -7 grid')

    # ------------------------------------------------------------------
    # 6. Oblique sharpness 6-cycle at c = 3 (Delta = -11)
    # ------------------------------------------------------------------
    z0_11 = (Fraction(-1, 10), Fraction(-3, 5))
    expected_11 = [
        z0_11,
        (Fraction(50, 93), Fraction(-40, 93)),
        (Fraction(-3, 89), Fraction(-53, 89)),
        (Fraction(25, 46), Fraction(-9, 23)),
        (Fraction(-2, 33), Fraction(-56, 99)),
        (Fraction(50, 103), Fraction(-43, 103)),
        z0_11,
    ]
    cur11 = z0_11
    norm_prod_11 = Fraction(1)
    cycle_rows: list[str] = []
    for idx in range(6):
        e.check(f'd11_step_{idx}', cur11 == expected_11[idx])
        fl = rect_floor(*cur11)
        x, y = rect_frac(*cur11)
        nrm = obl_norm(3, x, y)
        norm_prod_11 *= nrm
        cycle_rows.append(
            f'${idx}$ & ${rect_pair_tex(*cur11)}$ & $({fl[0]}, {fl[1]})$ & ${frac_tex(nrm)}$'
        )
        nxt = obl_step(3, *cur11)
        if nxt is None:
            raise RuntimeError(f'Delta=-11 6-cycle terminated at step {idx}')
        cur11 = nxt
    e.check('d11_returns_to_z0', cur11 == z0_11)
    e.check('d11_six_distinct', len(set(expected_11[:6])) == 6)
    e.check('d11_norm_product_one', norm_prod_11 == 1)
    e.emit('d11_cycle_period', 6, note='Period of verified oblique cycle at Delta = -11')
    e.emit_table('d11_cycle_table', ' \\\\\n'.join(cycle_rows) + ' \\\\')

    e.save()


if __name__ == '__main__':
    main()

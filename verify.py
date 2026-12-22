#!/usr/bin/env python3
"""
Standalone zero-dependency verification suite for:
  "Superquadratic Membership Query Lower Bounds for Convex Body Volume Estimation"
  by Qian Peng and Peiwei Wu.

Uses only the Python 3 standard library (math, random). Runs selected numerical
checks of key algebraic/geometric identities, small-dimensional adaptive-tree
instances, shifted-ellipsoid moment formulas, and core analytic inequalities
from Theorems 1, 2, and 3 (numerical falsification checks only; no formal
certification is supplied).

Run with:
  python3 -I -B -W error verify.py
"""

from __future__ import annotations

import math
import random


# ---------------------------------------------------------------------------
# Pure-stdlib numerical primitives (Gauss-Legendre, Gauss-Hermite, Jacobi)
# ---------------------------------------------------------------------------

def gauss_legendre(n: int) -> tuple[list[float], list[float]]:
    """Compute n-point Gauss-Legendre nodes and weights on [-1, 1]."""
    nodes = [0.0] * n
    weights = [0.0] * n
    m = (n + 1) // 2
    for i in range(m):
        x = math.cos(math.pi * (i + 0.75) / (n + 0.5))
        for _ in range(20):
            p0, p1 = 1.0, x
            for k in range(2, n + 1):
                p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
            dp = n * (x * p1 - p0) / (x * x - 1.0)
            dx = p1 / dp
            x -= dx
            if abs(dx) < 1e-15:
                break
        w = 2.0 / ((1.0 - x * x) * dp * dp)
        nodes[i] = -x
        nodes[n - 1 - i] = x
        weights[i] = w
        weights[n - 1 - i] = w
    return nodes, weights


def gauss_hermite_prob(n: int) -> tuple[list[float], list[float]]:
    """
    Compute n-point Gauss-Hermite quadrature for E[f(Z)], Z ~ N(0, 1),
    using Golub-Welsch / Newton on normalized probabilist Hermite polynomials.
    """
    # Standard physicist's Hermite nodes via Newton on orthonormalized H_n
    # Recurrence: phi_0 = pi^{-1/4}, phi_1 = sqrt(2)*x*phi_0,
    # phi_k = x*sqrt(2/k)*phi_{k-1} - sqrt((k-1)/k)*phi_{k-2},
    # phi_n'(x) = sqrt(2*n)*phi_{n-1}(x).
    # Initial approximations (Numerical Recipes / Abramowitz-Stegun).
    pim4 = math.pi ** (-0.25)
    m = (n + 1) // 2
    xs = [0.0] * n
    ws = [0.0] * n
    for i in range(m):
        if i == 0:
            z = math.sqrt(2 * n + 1) - 1.85575 * ((2 * n + 1) ** (-1.0 / 6.0))
        elif i == 1:
            z -= 1.14 * (n ** 0.426) / z
        elif i == 2:
            z = 1.86 * z - 0.86 * xs[0]
        elif i == 3:
            z = 1.91 * z - 0.91 * xs[1]
        else:
            z = 2.0 * z - xs[i - 2]
        for _ in range(30):
            p1 = pim4
            p2 = 0.0
            for j in range(1, n + 1):
                p3 = p2
                p2 = p1
                p1 = z * math.sqrt(2.0 / j) * p2 - math.sqrt((j - 1.0) / j) * p3
            pp = math.sqrt(2.0 * n) * p2
            dz = p1 / pp
            z -= dz
            if abs(dz) < 1e-14:
                break
        w = 2.0 / (pp * pp)
        xs[i] = z
        xs[n - 1 - i] = -z
        ws[i] = w
        ws[n - 1 - i] = w

    # Transform to Z ~ N(0, 1): x_std = sqrt(2) * z, w_std = w / sqrt(pi)
    rt2 = math.sqrt(2.0)
    inv_rtpi = 1.0 / math.sqrt(math.pi)
    pairs = sorted((x * rt2, w * inv_rtpi) for x, w in zip(xs, ws))
    return [p[0] for p in pairs], [p[1] for p in pairs]


def norm_cdf(x: float) -> float:
    return 0.5 * math.erfc(-x / math.sqrt(2.0))


def logsumexp_weighted(log_vals: list[float], weights: list[float]) -> float:
    m = max(log_vals)
    acc = sum(w * math.exp(lv - m) for lv, w in zip(log_vals, weights))
    return m + math.log(acc)


def sym_eigenvalues(mat: list[list[float]]) -> list[float]:
    """Jacobi eigenvalue algorithm for small real symmetric matrices."""
    n = len(mat)
    a = [row[:] for row in mat]
    for _ in range(50 * n * n):
        p, q, max_off = 0, 1, 0.0
        for i in range(n):
            for j in range(i + 1, n):
                v = abs(a[i][j])
                if v > max_off:
                    max_off = v
                    p, q = i, j
        if max_off < 1e-13:
            break
        diff = a[q][q] - a[p][p]
        if abs(a[p][q]) < 1e-30 * abs(diff):
            t = a[p][q] / diff
        else:
            phi = 0.5 * diff / a[p][q]
            t = 1.0 / (abs(phi) + math.sqrt(phi * phi + 1.0))
            if phi < 0.0:
                t = -t
        c = 1.0 / math.sqrt(1.0 + t * t)
        s = t * c
        tau = s / (1.0 + c)
        h = t * a[p][q]
        a[p][p] -= h
        a[q][q] += h
        a[p][q] = a[q][p] = 0.0
        for r in range(n):
            if r != p and r != q:
                arp, arq = a[r][p], a[r][q]
                a[r][p] = a[p][r] = arp - s * (arq + tau * arp)
                a[r][q] = a[q][r] = arq + s * (arp - tau * arq)
    return sorted(a[i][i] for i in range(n))


def clip_polygon_halfplane(
    poly: list[tuple[float, float]], ax: float, ay: float, rhs: float
) -> list[tuple[float, float]]:
    """Sutherland-Hodgman clip of 2D convex polygon by ax*x + ay*y <= rhs."""
    if not poly:
        return []
    out: list[tuple[float, float]] = []
    n = len(poly)
    for i in range(n):
        p1 = poly[i]
        p2 = poly[(i + 1) % n]
        v1 = ax * p1[0] + ay * p1[1] - rhs
        v2 = ax * p2[0] + ay * p2[1] - rhs
        in1 = v1 <= 1e-14
        in2 = v2 <= 1e-14
        if in1:
            out.append(p1)
        if in1 != in2:
            t = v1 / (v1 - v2)
            out.append((p1[0] + t * (p2[0] - p1[0]), p1[1] + t * (p2[1] - p1[1])))
    return out


def polygon_area(poly: list[tuple[float, float]]) -> float:
    if len(poly) < 3:
        return 0.0
    s = 0.0
    n = len(poly)
    for i in range(n):
        x1, y1 = poly[i]
        x2, y2 = poly[(i + 1) % n]
        s += x1 * y2 - x2 * y1
    return 0.5 * abs(s)


def halfspace_polygon_area(ineqs: list[tuple[float, float, float]], box: float = 10.0) -> float:
    poly = [(-box, -box), (box, -box), (box, box), (-box, box)]
    for ax, ay, rhs in ineqs:
        poly = clip_polygon_halfplane(poly, ax, ay, rhs)
        if not poly:
            return 0.0
    return polygon_area(poly)


# ---------------------------------------------------------------------------
# Suite 1: Elementary inequalities, PSD trace clipping, and 4-corner identity
# ---------------------------------------------------------------------------

def check_elementary_and_algebraic(rng: random.Random) -> None:
    print("=== [1/8] Elementary constants, PSD trace clipping, and 4-corner identity ===")

    # Theorem 1 exponential decay margin
    lhs_margin = math.log(202.0 / 180.0)
    rhs_margin = 0.5 * math.log(4.0 / 3.0)
    assert lhs_margin < rhs_margin
    print(
        f"  log(202/180) = {lhs_margin:.6f} < 0.5*log(4/3) = {rhs_margin:.6f} "
        f"(margin = {rhs_margin - lhs_margin:.6f})"
    )

    # 255-run median amplification and Markov capping gap
    med_fail = (4.0 / (3.0 * math.sqrt(2.0))) ** 255
    assert med_fail < 1.0 / 65536.0
    assert 2.0 / 65536.0 < 1.0 / 6144.0
    print(
        f"  (4/(3*sqrt(2)))^255 = {med_fail:.3e} < 2^-16 = {1/65536:.3e}; "
        f"2/65536 = {2/65536:.6f} < 1/6144 = {1/6144:.6f}"
    )

    # |log(1+x)| <= 2|x| on [-1/2, 1/2]
    for i in range(1001):
        x = -0.5 + i / 1000.0
        assert abs(math.log1p(x)) <= 2.0 * abs(x) + 1e-12

    # |(1+z)^N - 1| <= 2 N |z| for N|z| <= 1/2
    for n_rows in (1, 2, 5, 100, 10**6):
        for sign in (-1.0, 1.0):
            for t in (0.001, 0.1, 0.49, 0.5):
                z = sign * t / n_rows
                assert abs((1.0 + z) ** n_rows - 1.0) <= 2.0 * n_rows * abs(z) + 1e-12

    # PSD trace-product clipping inequality: tr(AB) >= n - tr(I-A)_+ - tr(I-B)_+
    psd_trials = 0
    for dim in (2, 4, 6, 8):
        for _ in range(80):
            ga = [[rng.gauss(0.0, 1.0) for _ in range(dim)] for _ in range(dim)]
            gb = [[rng.gauss(0.0, 1.0) for _ in range(dim)] for _ in range(dim)]
            sa = rng.uniform(0.1, 2.5) / dim
            sb = rng.uniform(0.1, 2.5) / dim
            mat_a = [[sa * sum(ga[i][k] * ga[j][k] for k in range(dim)) for j in range(dim)] for i in range(dim)]
            mat_b = [[sb * sum(gb[i][k] * gb[j][k] for k in range(dim)) for j in range(dim)] for i in range(dim)]
            eig_a = sym_eigenvalues(mat_a)
            eig_b = sym_eigenvalues(mat_b)
            def_a = sum(max(0.0, 1.0 - ev) for ev in eig_a)
            def_b = sum(max(0.0, 1.0 - ev) for ev in eig_b)
            tr_ab = sum(mat_a[i][j] * mat_b[j][i] for i in range(dim) for j in range(dim))
            assert tr_ab >= dim - def_a - def_b - 1e-9
            psd_trials += 1

    # Four-corner cancellation R11 + R22 - R12 - R21 = 2 (G1 - G2).(H1 - H2)
    max_4c_err = 0.0
    for dim in (1, 5, 25):
        for _ in range(50):
            g1 = [rng.gauss(0.0, 1.0) for _ in range(dim)]
            g2 = [rng.gauss(0.0, 1.0) for _ in range(dim)]
            h1 = [rng.gauss(0.0, 1.0) for _ in range(dim)]
            h2 = [rng.gauss(0.0, 1.0) for _ in range(dim)]
            r11 = sum((a + b) ** 2 for a, b in zip(g1, h1))
            r22 = sum((a + b) ** 2 for a, b in zip(g2, h2))
            r12 = sum((a + b) ** 2 for a, b in zip(g1, h2))
            r21 = sum((a + b) ** 2 for a, b in zip(g2, h1))
            u_stat = sum((a - b) * (c - d) for a, b, c, d in zip(g1, g2, h1, h2))
            max_4c_err = max(max_4c_err, abs((r11 + r22 - r12 - r21) - 2.0 * u_stat))
    assert max_4c_err < 1e-11
    print(f"  PSD trace-clipping passed ({psd_trials} trials); 4-corner identity max err = {max_4c_err:.2e}.")
    print("  PASS")


# ---------------------------------------------------------------------------
# Suite 2: Theorem 1 two-block polytope volume identity (Eq. (8))
# ---------------------------------------------------------------------------

def check_two_block_volume_identity(rng: random.Random) -> None:
    print("\n=== [2/8] Theorem 1 (Lemma 2.3): Two-block polytope volume identity vol_{n+1}(K) = (2/(n+1)) vol_n(B_h) ===")
    gl_x, gl_w = gauss_legendre(40)
    max_rel_err = 0.0
    total_cases = 0

    # n = 1: exact 2D polygon K vs exact 1D interval B_h
    for _ in range(10):
        xs = [rng.gauss(0.0, 1.0) for _ in range(6)] + [2.0, -2.0]
        ys = [rng.gauss(0.0, 1.0) for _ in range(7)] + [2.0, -2.0]
        ineqs_k = [(xi, -1.0, 1.0) for xi in xs] + [(yi, 1.0, 1.0) for yi in ys]
        vol_k = halfspace_polygon_area(ineqs_k)
        avg = [0.5 * (xi + yi) for xi in xs for yi in ys]
        x_hi = 1.0 / max(avg)
        x_lo = 1.0 / min(avg)
        vol_bh = x_hi - x_lo
        rel_err = abs(vol_k / vol_bh - 1.0)
        max_rel_err = max(max_rel_err, rel_err)
        assert rel_err < 1e-12
        total_cases += 1

    # n = 2: exact 2D polygon B_h vs exact 3D volume of K via exact vertex-t breakpoints.
    # Between consecutive vertex t-coordinates of K, the slice area Area(K_t) is an exact
    # quadratic polynomial in t, so 3-point Gauss-Legendre integrates it to machine precision.
    gl3_x, gl3_w = gauss_legendre(3)
    for _ in range(8):
        xs2 = [(rng.gauss(0.0, 1.0), rng.gauss(0.0, 1.0)) for _ in range(6)] + [
            (2.0, 0.0), (-2.0, 0.0), (0.0, 2.0), (0.0, -2.0)
        ]
        ys2 = [(rng.gauss(0.0, 1.0), rng.gauss(0.0, 1.0)) for _ in range(7)] + [
            (2.0, 0.0), (-2.0, 0.0), (0.0, 2.0), (0.0, -2.0)
        ]
        # Exact 2D polygon area of B_h
        ineqs_bh = [(0.5 * (x[0] + y[0]), 0.5 * (x[1] + y[1]), 1.0) for x in xs2 for y in ys2]
        vol_bh = halfspace_polygon_area(ineqs_bh)

        # Planes of K: a*x1 + b*x2 + c*t <= 1
        planes = [(x[0], x[1], -1.0) for x in xs2] + [(y[0], y[1], 1.0) for y in ys2]
        n_pl = len(planes)
        t_breaks: list[float] = [-1.0, 1.0]
        for i in range(n_pl):
            a1, b1, c1 = planes[i]
            for j in range(i + 1, n_pl):
                a2, b2, c2 = planes[j]
                # Cross product minors for rows i, j
                m1 = b1 * c2 - c1 * b2
                m2 = c1 * a2 - a1 * c2
                m3 = a1 * b2 - b1 * a2
                for k in range(j + 1, n_pl):
                    a3, b3, c3 = planes[k]
                    det = a3 * m1 + b3 * m2 + c3 * m3
                    if abs(det) < 1e-11:
                        continue
                    # Solve [a1 b1 c1; a2 b2 c2; a3 b3 c3] * (x1, x2, t) = (1, 1, 1)
                    inv_d = 1.0 / det
                    x1 = ((b2 * c3 - c2 * b3) - (b1 * c3 - c1 * b3) + m1) * inv_d
                    x2 = ((c2 * a3 - a2 * c3) - (c1 * a3 - a1 * c3) + m2) * inv_d
                    tv = ((a2 * b3 - b2 * a3) - (a1 * b3 - b1 * a3) + m3) * inv_d
                    feasible = True
                    for ap, bp, cp in planes:
                        if ap * x1 + bp * x2 + cp * tv > 1.0 + 1e-9:
                            feasible = False
                            break
                    if feasible:
                        t_breaks.append(tv)

        t_breaks.sort()
        uniq_t: list[float] = [t_breaks[0]]
        for tv in t_breaks[1:]:
            if tv - uniq_t[-1] > 1e-11:
                uniq_t.append(tv)

        vol_k = 0.0
        for idx in range(len(uniq_t) - 1):
            a_t, b_t = uniq_t[idx], uniq_t[idx + 1]
            mid = 0.5 * (a_t + b_t)
            half = 0.5 * (b_t - a_t)
            sub_acc = 0.0
            for xi_gl, wi_gl in zip(gl3_x, gl3_w):
                t = mid + half * xi_gl
                ineqs_t = [(x[0], x[1], 1.0 + t) for x in xs2] + [(y[0], y[1], 1.0 - t) for y in ys2]
                sub_acc += wi_gl * halfspace_polygon_area(ineqs_t)
            vol_k += half * sub_acc

        rel_err = abs(vol_k / ((2.0 / 3.0) * vol_bh) - 1.0)
        max_rel_err = max(max_rel_err, rel_err)
        assert rel_err < 1e-12, f"n=2 rel_err={rel_err}"
        total_cases += 1

    print(f"  Verified {total_cases} random polytopes (n=1,2 exact vertex-breakpoint integration); max rel err = {max_rel_err:.2e}.")
    print("  PASS")


# ---------------------------------------------------------------------------
# Suite 3: Theorem 1 radial ellipsoid integral (n=1..200) & mixed derivative
# ---------------------------------------------------------------------------

def check_radial_ellipsoid_and_mixed_integral() -> None:
    print("\n=== [3/8] Theorem 1 (Lemmas 3.1-3.2): Radial ellipsoid integral (n=1..200) & mixed-derivative identity ===")
    max_log_err = 0.0
    checked_pairs = 0

    # n = 1 exact two-point average on S^0 = {-1, +1}
    for norm_w in (0.0, 0.1, 0.3, 0.6, 0.85):
        lhs = 0.5 * ((1.0 + norm_w) ** (-1) + (1.0 - norm_w) ** (-1))
        rhs = (1.0 - norm_w * norm_w) ** (-1)
        err = abs(math.log(lhs) - math.log(rhs))
        max_log_err = max(max_log_err, err)
        assert err < 1e-12
        checked_pairs += 1

    # Every integer n = 2..200 via exact substitution z = cos(theta), theta in [0, pi]:
    # E[(1 + ||w|| u_1)^{-n}] = int_0^pi (1 + ||w|| cos(theta))^{-n} sin^{n-2}(theta) dtheta
    #                           / int_0^pi sin^{n-2}(theta) dtheta
    # Using 120-pt Gauss-Legendre on [0, pi] (analytic integrand, exponential accuracy).
    gl_x, gl_w = gauss_legendre(120)
    thetas = [0.5 * math.pi * (x + 1.0) for x in gl_x]
    cos_t = [math.cos(th) for th in thetas]
    log_sin_t = [math.log(math.sin(th)) for th in thetas]

    for dim in range(2, 201):
        base_logs = [(dim - 2) * ls for ls in log_sin_t]
        log_denom = logsumexp_weighted(base_logs, gl_w)
        for norm_w in (0.0, 0.05, 0.25, 0.5, 0.8):
            num_logs = [bl - dim * math.log1p(norm_w * ct) for bl, ct in zip(base_logs, cos_t)]
            log_lhs = logsumexp_weighted(num_logs, gl_w) - log_denom
            log_rhs = -0.5 * (dim + 1) * math.log1p(-norm_w * norm_w)
            err = abs(log_lhs - log_rhs)
            max_log_err = max(max_log_err, err)
            assert err < 1e-11, f"n={dim}, ||w||={norm_w}, err={err}"
            checked_pairs += 1

    # Mixed-derivative integral identity:
    # ((z0 + w0)/2 + zeta)^{-n} = int_{z0}^inf int_{w0}^inf (n(n+1)/4) ((y+y')/2 + zeta)^{-n-2} dy' dy
    # Change of variables: y = z0 + rho*tau, y' = w0 + rho*(1-tau), rho = 4*(1-r)/r on (r, tau) in (0,1]x[0,1]
    # with Jacobian rho * 4/r^2 (smooth everywhere on [0, 1]^2, eliminating the (0,0) corner singularity).
    gl_m_x, gl_m_w = gauss_legendre(40)
    pts01 = [0.5 * (x + 1.0) for x in gl_m_x]
    wts01 = [0.5 * w for w in gl_m_w]

    max_mix_err = 0.0
    for dim in (2, 5, 12):
        pref = 0.25 * dim * (dim + 1)
        for z0, w0, zeta in ((3.0, 3.5, 0.4), (4.0, 2.5, -0.7)):
            exact = ((z0 + w0) / 2.0 + zeta) ** (-dim)
            val = 0.0
            for r_val, wr in zip(pts01, wts01):
                rho = 4.0 * (1.0 - r_val) / r_val
                jac_r = rho * (4.0 / (r_val * r_val))
                for tau, wt in zip(pts01, wts01):
                    y = z0 + rho * tau
                    yp = w0 + rho * (1.0 - tau)
                    val += wr * wt * jac_r * pref * (0.5 * (y + yp) + zeta) ** (-dim - 2)
            rel_err = abs(val - exact) / exact
            max_mix_err = max(max_mix_err, rel_err)
            assert rel_err < 1e-12, f"dim={dim}, rel_err={rel_err}"

    print(
        f"  Ellipsoid angular integral verified for ALL n=1..200 ({checked_pairs} pairs); "
        f"max log err = {max_log_err:.2e}."
    )
    print(f"  Mixed-derivative integral verified (6 cases); max rel err = {max_mix_err:.2e}.")
    print("  PASS")


# ---------------------------------------------------------------------------
# Suite 4: Theorem 1 adaptive 2-query decision tree (72-pt Gauss-Hermite)
# ---------------------------------------------------------------------------

def _row_interval(queries: list[tuple[float, float, bool]]) -> tuple[float, float]:
    lo, hi = -math.inf, math.inf
    for x_val, rhs, is_gt in queries:
        if x_val > 0.0:
            if is_gt:
                lo = max(lo, rhs / x_val)
            else:
                hi = min(hi, rhs / x_val)
        elif x_val < 0.0:
            if is_gt:
                hi = min(hi, rhs / x_val)
            else:
                lo = max(lo, rhs / x_val)
        else:
            if (is_gt and 0.0 <= rhs) or ((not is_gt) and 0.0 > rhs):
                return 1.0, -1.0
    return lo, hi


def _trunc_norm_prob_mean(lo: float, hi: float, shifts: list[float]) -> tuple[list[float], list[float]]:
    n_pts = len(shifts)
    if lo >= hi:
        return [0.0] * n_pts, [0.0] * n_pts
    inv_rt2pi = 1.0 / math.sqrt(2.0 * math.pi)
    probs = [0.0] * n_pts
    means = [0.0] * n_pts
    lo_inf = (lo == -math.inf)
    hi_inf = (hi == math.inf)
    for idx, sh in enumerate(shifts):
        if lo_inf:
            pa, fa = 0.0, 0.0
        else:
            a = lo - sh
            pa = norm_cdf(a)
            fa = math.exp(-0.5 * a * a) * inv_rt2pi
        if hi_inf:
            pb, fb = 1.0, 0.0
        else:
            b = hi - sh
            pb = norm_cdf(b)
            fb = math.exp(-0.5 * b * b) * inv_rt2pi
        pr = pb - pa
        if pr > 1e-300:
            probs[idx] = pr
            means[idx] = (fa - fb) / pr
    return probs, means


def check_adaptive_tree_exact(rng: random.Random) -> None:
    print("\n=== [4/8] Theorem 1 (Lemmas 4.1-4.3): Adaptive 2-query tree (72-pt Gauss-Hermite + 2D MC) ===")

    # Part A: 1D 72-point Gauss-Hermite numerical quadrature (non-polynomial CDF products)
    n_rows = 3
    lam = 0.4
    q_queries = 2
    x1 = 0.9
    t1 = 0.15

    # Genuinely adaptive query 2 depending on both first-violation answers (a1, b1)
    x2_map: dict[tuple[int, int], float] = {}
    t2_map: dict[tuple[int, int], float] = {}
    for a1 in range(n_rows + 1):
        for b1 in range(n_rows + 1):
            x2_map[(a1, b1)] = (0.7 + 0.2 * a1) * (1.0 if (a1 + b1) % 2 == 0 else -1.0)
            t2_map[(a1, b1)] = -0.3 + 0.15 * (a1 - b1)

    gh_x, gh_w = gauss_hermite_prob(72)
    n_gh = len(gh_x)
    lam_gh = [lam * x for x in gh_x]

    # Verify quadrature accuracy on moments of N(0,1)
    assert abs(sum(gh_w) - 1.0) < 1e-13
    assert abs(sum(w * x * x for x, w in zip(gh_x, gh_w)) - 1.0) < 1e-13

    total_prob = 0.0
    energy_sum = 0.0
    energy_diag_sum = 0.0
    stein_max_err_g = 0.0
    stein_max_err_h = 0.0
    entropy_gh = 0.0
    e_delta_g = 0.0
    e_delta_h = 0.0
    e_cg_ch = 0.0
    active_leaves = 0

    for a1 in range(n_rows + 1):
        for b1 in range(n_rows + 1):
            xq2 = x2_map[(a1, b1)]
            tq2 = t2_map[(a1, b1)]
            for a2 in range(n_rows + 1):
                for b2 in range(n_rows + 1):
                    px = [1.0] * n_gh
                    mux: list[list[float]] = []
                    empty = False
                    for r in range(1, n_rows + 1):
                        qs: list[tuple[float, float, bool]] = []
                        if a1 == 0 or r < a1:
                            qs.append((x1, 1.0 + t1, False))
                        elif r == a1:
                            qs.append((x1, 1.0 + t1, True))
                        if a2 == 0 or r < a2:
                            qs.append((xq2, 1.0 + tq2, False))
                        elif r == a2:
                            qs.append((xq2, 1.0 + tq2, True))
                        lo, hi = _row_interval(qs)
                        if lo >= hi:
                            empty = True
                            break
                        pr, mr = _trunc_norm_prob_mean(lo, hi, lam_gh)
                        px = [u * v for u, v in zip(px, pr)]
                        mux.append(mr)
                    if empty:
                        continue

                    py = [1.0] * n_gh
                    muy: list[list[float]] = []
                    for r in range(1, n_rows + 1):
                        qs = []
                        if b1 == 0 or r < b1:
                            qs.append((x1, 1.0 - t1, False))
                        elif r == b1:
                            qs.append((x1, 1.0 - t1, True))
                        if b2 == 0 or r < b2:
                            qs.append((xq2, 1.0 - tq2, False))
                        elif r == b2:
                            qs.append((xq2, 1.0 - tq2, True))
                        lo, hi = _row_interval(qs)
                        if lo >= hi:
                            empty = True
                            break
                        pr, mr = _trunc_norm_prob_mean(lo, hi, lam_gh)
                        py = [u * v for u, v in zip(py, pr)]
                        muy.append(mr)
                    if empty:
                        continue

                    p_leaf_x = sum(w * p for w, p in zip(gh_w, px))
                    p_leaf_y = sum(w * p for w, p in zip(gh_w, py))
                    p_leaf = p_leaf_x * p_leaf_y
                    if p_leaf < 1e-14:
                        continue
                    active_leaves += 1
                    total_prob += p_leaf

                    bg = [lam * sum(mux[r][k] for r in range(n_rows)) for k in range(n_gh)]
                    bh = [lam * sum(muy[r][k] for r in range(n_rows)) for k in range(n_gh)]

                    post_g = [w * p / p_leaf_x for w, p in zip(gh_w, px)]
                    mg = sum(pg * x for pg, x in zip(post_g, gh_x))
                    cg = sum(pg * (x - mg) ** 2 for pg, x in zip(post_g, gh_x))
                    rhs_g = sum(pg * (x - mg) * b_val for pg, x, b_val in zip(post_g, gh_x, bg))
                    stein_max_err_g = max(stein_max_err_g, abs((cg - 1.0) - rhs_g))

                    post_h = [w * p / p_leaf_y for w, p in zip(gh_w, py)]
                    mh = sum(ph * x for ph, x in zip(post_h, gh_x))
                    ch = sum(ph * (x - mh) ** 2 for ph, x in zip(post_h, gh_x))
                    rhs_h = sum(ph * (x - mh) * b_val for ph, x, b_val in zip(post_h, gh_x, bh))
                    stein_max_err_h = max(stein_max_err_h, abs((ch - 1.0) - rhs_h))

                    eg_sq = sum(pg * b_val * b_val for pg, b_val in zip(post_g, bg))
                    eh_sq = sum(ph * b_val * b_val for ph, b_val in zip(post_h, bh))
                    energy_sum += p_leaf * (eg_sq + eh_sq)

                    diag_g = sum(
                        post_g[k] * (lam * lam) * sum(mux[r][k] ** 2 for r in range(n_rows))
                        for k in range(n_gh)
                    )
                    diag_h = sum(
                        post_h[k] * (lam * lam) * sum(muy[r][k] ** 2 for r in range(n_rows))
                        for k in range(n_gh)
                    )
                    energy_diag_sum += p_leaf * (diag_g + diag_h)

                    ent_x = sum(w * p * (-math.log(p)) for w, p in zip(gh_w, px) if p > 1e-300) * p_leaf_y
                    ent_y = sum(w * p * (-math.log(p)) for w, p in zip(gh_w, py) if p > 1e-300) * p_leaf_x
                    entropy_gh += ent_x + ent_y

                    e_delta_g += p_leaf * max(0.0, 1.0 - cg)
                    e_delta_h += p_leaf * max(0.0, 1.0 - ch)
                    e_cg_ch += p_leaf * (cg * ch)

    energy_cap = 4.0 * (lam * lam) * q_queries * math.log(n_rows + 1)
    cross_diff = abs(energy_sum - energy_diag_sum)
    assert abs(total_prob - 1.0) < 1e-12
    assert stein_max_err_g < 1e-11
    assert stein_max_err_h < 1e-11
    assert cross_diff < 1e-11
    assert energy_sum <= 2.0 * (lam * lam) * entropy_gh + 1e-11
    assert energy_sum <= energy_cap + 1e-11
    assert e_delta_g + e_delta_h <= math.sqrt(2.0 * energy_cap) + 1e-11
    assert e_cg_ch >= 1.0 - (e_delta_g + e_delta_h) - 1e-11

    print(f"  [1D 72-pt Gauss-Hermite numerical quadrature, {active_leaves} active leaves] total prob = {total_prob:.14f}")
    print(f"    Max Gaussian regression err (Lemma 4.3): G={stein_max_err_g:.2e}, H={stein_max_err_h:.2e}")
    print(f"    Cross-term cancellation diff (Lemma 4.2) = {cross_diff:.2e}")
    print(
        f"    Energy bound (Lemma 4.2): E[||B_G||^2+||B_H||^2]={energy_sum:.6f} "
        f"<= 2*lam^2*H(T|G,H)={2*lam*lam*entropy_gh:.6f} <= cap={energy_cap:.6f}"
    )
    print(
        f"    Deficit bound (Lemma 4.3): E[Delta_G+Delta_H]={e_delta_g+e_delta_h:.6f} "
        f"<= sqrt(8*n*lam^2*q*log(N+1))={math.sqrt(2*energy_cap):.6f}"
    )
    print(f"    Trace bound (Lemma 4.3): E[C_G*C_H]={e_cg_ch:.6f} >= 1-E[Delta_G+Delta_H]={1-e_delta_g-e_delta_h:.6f}")

    # Part B: 2D adaptive 2-query Monte Carlo verification of matrix Stein identity & block independence
    lam2 = 0.35
    x1_0, x1_1, t1_2 = 0.8, -0.3, 0.1
    x2_tbl = {}
    t2_tbl = {}
    for a1 in range(n_rows + 1):
        for b1 in range(n_rows + 1):
            ang = 0.7 * a1 + 1.3 * b1 + 0.2
            rad = 0.6 + 0.15 * ((a1 + b1) % 3)
            x2_tbl[(a1, b1)] = (rad * math.cos(ang), rad * math.sin(ang))
            t2_tbl[(a1, b1)] = -0.2 + 0.12 * (a1 - b1)

    # Accumulate per-leaf sufficient statistics in a single streaming pass (60,000 samples)
    stats: dict[int, list[float]] = {}
    # Each entry: [cnt, sum_g0, sum_g1, sum_h0, sum_h1,
    #              g00, g01, g11, h00, h01, h11,
    #              gsg00, gsg01, gsg10, gsg11, sg0, sg1,
    #              hsh00, hsh01, hsh10, hsh11, sh0, sh1,
    #              gh00, gh01, gh10, gh11]
    n_mc = 60_000
    gauss = rng.gauss
    for _ in range(n_mc):
        g0, g1 = gauss(0.0, 1.0), gauss(0.0, 1.0)
        h0, h1 = gauss(0.0, 1.0), gauss(0.0, 1.0)
        z0 = (gauss(0.0, 1.0), gauss(0.0, 1.0), gauss(0.0, 1.0))
        z1 = (gauss(0.0, 1.0), gauss(0.0, 1.0), gauss(0.0, 1.0))
        w0 = (gauss(0.0, 1.0), gauss(0.0, 1.0), gauss(0.0, 1.0))
        w1 = (gauss(0.0, 1.0), gauss(0.0, 1.0), gauss(0.0, 1.0))

        # Step 1
        rhs_x1 = 1.0 + t1_2
        rhs_y1 = 1.0 - t1_2
        a1 = 0
        for r in range(3):
            if (z0[r] + lam2 * g0) * x1_0 + (z1[r] + lam2 * g1) * x1_1 > rhs_x1:
                a1 = r + 1
                break
        b1 = 0
        for r in range(3):
            if (w0[r] + lam2 * h0) * x1_0 + (w1[r] + lam2 * h1) * x1_1 > rhs_y1:
                b1 = r + 1
                break

        # Adaptive Step 2
        x2_0, x2_1 = x2_tbl[(a1, b1)]
        t2_val = t2_tbl[(a1, b1)]
        rhs_x2 = 1.0 + t2_val
        rhs_y2 = 1.0 - t2_val
        a2 = 0
        for r in range(3):
            if (z0[r] + lam2 * g0) * x2_0 + (z1[r] + lam2 * g1) * x2_1 > rhs_x2:
                a2 = r + 1
                break
        b2 = 0
        for r in range(3):
            if (w0[r] + lam2 * h0) * x2_0 + (w1[r] + lam2 * h1) * x2_1 > rhs_y2:
                b2 = r + 1
                break

        lid = ((a1 * 4 + b1) * 4 + a2) * 4 + b2
        sg0 = lam2 * (z0[0] + z0[1] + z0[2])
        sg1 = lam2 * (z1[0] + z1[1] + z1[2])
        sh0 = lam2 * (w0[0] + w0[1] + w0[2])
        sh1 = lam2 * (w1[0] + w1[1] + w1[2])

        st = stats.get(lid)
        if st is None:
            st = [0.0] * 27
            stats[lid] = st
        st[0] += 1.0
        st[1] += g0; st[2] += g1; st[3] += h0; st[4] += h1
        st[5] += g0 * g0; st[6] += g0 * g1; st[7] += g1 * g1
        st[8] += h0 * h0; st[9] += h0 * h1; st[10] += h1 * h1
        st[11] += g0 * sg0; st[12] += g0 * sg1; st[13] += g1 * sg0; st[14] += g1 * sg1
        st[15] += sg0; st[16] += sg1
        st[17] += h0 * sh0; st[18] += h0 * sh1; st[19] += h1 * sh0; st[20] += h1 * sh1
        st[21] += sh0; st[22] += sh1
        st[23] += g0 * h0; st[24] += g0 * h1; st[25] += g1 * h0; st[26] += g1 * h1

    tested_leaves = 0
    mc_err_g = 0.0
    mc_err_h = 0.0
    mc_cross = 0.0
    for st in stats.values():
        cnt = st[0]
        if cnt < 1500:
            continue
        tested_leaves += 1
        mg0, mg1 = st[1] / cnt, st[2] / cnt
        mh0, mh1 = st[3] / cnt, st[4] / cnt
        msg0, msg1 = st[15] / cnt, st[16] / cnt
        msh0, msh1 = st[21] / cnt, st[22] / cnt
        cg00 = st[5] / cnt - mg0 * mg0
        cg01 = st[6] / cnt - mg0 * mg1
        cg11 = st[7] / cnt - mg1 * mg1
        ch00 = st[8] / cnt - mh0 * mh0
        ch01 = st[9] / cnt - mh0 * mh1
        ch11 = st[10] / cnt - mh1 * mh1
        rg00 = st[11] / cnt - mg0 * msg0
        rg01 = st[12] / cnt - mg0 * msg1
        rg10 = st[13] / cnt - mg1 * msg0
        rg11 = st[14] / cnt - mg1 * msg1
        rh00 = st[17] / cnt - mh0 * msh0
        rh01 = st[18] / cnt - mh0 * msh1
        rh10 = st[19] / cnt - mh1 * msh0
        rh11 = st[20] / cnt - mh1 * msh1
        mc_err_g = max(mc_err_g, abs(cg00 - 1.0 - rg00), abs(cg01 - rg01), abs(cg01 - rg10), abs(cg11 - 1.0 - rg11))
        mc_err_h = max(mc_err_h, abs(ch00 - 1.0 - rh00), abs(ch01 - rh01), abs(ch01 - rh10), abs(ch11 - 1.0 - rh11))
        mc_cross = max(
            mc_cross,
            abs(st[23] / cnt - mg0 * mh0),
            abs(st[24] / cnt - mg0 * mh1),
            abs(st[25] / cnt - mg1 * mh0),
            abs(st[26] / cnt - mg1 * mh1),
        )

    assert tested_leaves >= 4
    assert mc_err_g < 0.12 and mc_err_h < 0.12 and mc_cross < 0.12
    print(
        f"  [2D MC, {tested_leaves} leaves >= 1500 samples] max Stein err G={mc_err_g:.4f}, "
        f"H={mc_err_h:.4f}, max |Cov(G,H|leaf)|={mc_cross:.4f}"
    )
    print("  PASS")


# ---------------------------------------------------------------------------
# Suite 5: Theorem 2 ellipsoid mean/covariance formulas & Eq. (28) constants
# ---------------------------------------------------------------------------

def check_theorem2_ellipsoid_moments() -> None:
    print("\n=== [5/8] Theorem 2 (Lemma 5.1): Shifted-ellipsoid moment formulas & Eq. (28) constants ===")
    # By rotational symmetry around v = xi/r, evaluate I_0, I_1 (along v), and I_2 (parallel and
    # orthogonal to v) via 120-pt Gauss-Legendre in theta on [0, pi], verifying
    # m_z = (n/(n+1)) I_1/I_0 = -xi/(z^2 - r^2) and
    # S_z = (n/(n+2)) I_2/I_0 = C_z + m_z m_z^T to machine precision!
    gl_x, gl_w = gauss_legendre(120)
    thetas = [0.5 * math.pi * (x + 1.0) for x in gl_x]
    cos_t = [math.cos(th) for th in thetas]
    sin_t = [math.sin(th) for th in thetas]
    log_sin_t = [math.log(s) for s in sin_t]

    max_mean_err = 0.0
    max_cov_par_err = 0.0
    max_cov_perp_err = 0.0

    for dim in (2, 3, 5, 10, 50):
        base_logs = [(dim - 2) * ls for ls in log_sin_t]
        log_denom = logsumexp_weighted(base_logs, gl_w)
        z_val = 3.5
        for r_norm in (0.1, 0.5, 1.2):
            w_norm = r_norm / z_val
            # Shift logs by -log_I0 for numerical stability across large dim
            l0_terms = [bl - dim * math.log(z_val + r_norm * ct) for bl, ct in zip(base_logs, cos_t)]
            log_i0 = logsumexp_weighted(l0_terms, gl_w) - log_denom
            # Compute normalized weights p_k = w_k * exp(l0_terms[k] - log_denom - log_i0)
            norm_w = [w * math.exp(lt - log_denom - log_i0) for w, lt in zip(gl_w, l0_terms)]
            inv_denom = [1.0 / (z_val + r_norm * ct) for ct in cos_t]

            # I_1 / I_0 along v:
            mean_par = (dim / (dim + 1.0)) * sum(nw * ct * iden for nw, ct, iden in zip(norm_w, cos_t, inv_denom))
            # I_2 / I_0 parallel (u_1^2) and orthogonal ((1 - u_1^2)/(n-1)):
            s2_par = (dim / (dim + 2.0)) * sum(
                nw * (ct * ct) * (iden * iden) for nw, ct, iden in zip(norm_w, cos_t, inv_denom)
            )
            s2_perp = (dim / (dim + 2.0)) * sum(
                nw * ((st * st) / (dim - 1.0)) * (iden * iden)
                for nw, st, iden in zip(norm_w, sin_t, inv_denom)
            )
            cov_par = s2_par - mean_par * mean_par
            cov_perp = s2_perp

            # Theoretical formulas:
            # m_z = -r / (z^2 - r^2) along v
            # C_z = (I - ww^T)^{-1} / ((n+2)(z^2 - r^2)):
            #   parallel eigenvalue = 1 / ((1 - w^2)(n+2)(z^2 - r^2)) = z^2 / ((n+2)(z^2 - r^2)^2)
            #   perp eigenvalue     = 1 / ((n+2)(z^2 - r^2))
            m_th = -r_norm / (z_val * z_val - r_norm * r_norm)
            c_par_th = 1.0 / ((1.0 - w_norm * w_norm) * (dim + 2.0) * (z_val * z_val - r_norm * r_norm))
            c_perp_th = 1.0 / ((dim + 2.0) * (z_val * z_val - r_norm * r_norm))

            max_mean_err = max(max_mean_err, abs(mean_par - m_th))
            max_cov_par_err = max(max_cov_par_err, abs(cov_par - c_par_th))
            max_cov_perp_err = max(max_cov_perp_err, abs(cov_perp - c_perp_th))

    assert max_mean_err < 1e-12
    assert max_cov_par_err < 1e-12
    assert max_cov_perp_err < 1e-12

    # Check Theorem 2 Eq. (28) numerical constants for Tasks 1 and 2
    assert 4.4 * (202.0 / 180.0) < 5.1
    assert 1.2 + 1.1**2 < 3.0
    assert 5.1**2 < 27.0
    assert (3.5 - math.sqrt(1.5)) / (3.5 + math.sqrt(1.5)) > 0.2
    assert (3.5**2 / 4.0 - 1.3) / 27.0 > 0.2**2

    print(
        f"  120-pt Gauss-Legendre quadrature across n=2,3,5,10,50: max mean err={max_mean_err:.2e}, "
        f"max cov_par err={max_cov_par_err:.2e}, max cov_perp err={max_cov_perp_err:.2e}."
    )
    print("  Selected Lemma 5.1 moment formulas & Task 1/2 correlation constant checks passed.")
    print("  PASS")


# ---------------------------------------------------------------------------
# Suite 6: Theorem 3 Rademacher sign bound Eq. (29) & 6th-moment drift Eq. (37)
# ---------------------------------------------------------------------------

def check_theorem3_sign_and_drift(rng: random.Random) -> None:
    print("\n=== [6/8] Theorem 3 (Lemmas 6.1, 6.3, 6.4): Rademacher sign bound, monotonicity & 6th-moment drift ===")

    # Exact degree-4..6 sum-of-squares remainder: 15 x^2 + 6 x s + s^2 = (s + 3x)^2 + 6 x^2 >= 0
    for ix in range(-50, 51):
        x = ix / 50.0
        for is_ in range(-50, 51):
            s = is_ / 10.0
            rem = 15.0 * x * x + 6.0 * x * s + s * s
            sos = (s + 3.0 * x) ** 2 + 6.0 * x * x
            assert abs(rem - sos) < 1e-12 and rem >= -1e-15

    # Clipped-mean derivative m'(c) = -beta Cov(v, t) <= 0 on a sample chord
    gl_x, gl_w = gauss_legendre(40)
    a_minus, a_plus, r0, beta = 1.7, 2.3, 1.5, 2.5
    half = 0.5 * (a_plus + a_minus)
    mid = 0.5 * (a_plus - a_minus)
    ts = [mid + half * x for x in gl_x]
    vs = [max(-r0, min(r0, t)) for t in ts]

    def clipped_mean(c_val: float) -> float:
        lws = [-0.5 * beta * (t + c_val) ** 2 for t in ts]
        m = max(lws)
        wts = [w * math.exp(lw - m) for w, lw in zip(gl_w, lws)]
        return sum(wt * v for wt, v in zip(wts, vs)) / sum(wts)

    prev = clipped_mean(-2.0)
    for step in range(1, 41):
        cur = clipped_mean(-2.0 + 0.1 * step)
        assert cur <= prev + 1e-12
        prev = cur

    # Rademacher sign estimate Eq. (29) on 41 sampled thresholds with orthogonal vectors (sum a_j b_j = 0)
    dim_s = 200
    ell_s = math.log(dim_s)
    a_vec = [rng.uniform(-1.0, 1.0) for _ in range(dim_s)]
    na = math.sqrt(sum(v * v for v in a_vec))
    a_vec = [0.8 * v / na for v in a_vec]
    b_vec = [rng.uniform(-1.0, 1.0) for _ in range(dim_s)]
    dot_ab = sum(x * y for x, y in zip(a_vec, b_vec))
    dot_aa = sum(x * x for x in a_vec)
    b_vec = [y - (dot_ab / dot_aa) * x for x, y in zip(a_vec, b_vec)]
    nb = math.sqrt(sum(v * v for v in b_vec))
    b_vec = [v / nb for v in b_vec]

    n_trials_s = 20_000
    zs = [-2.0 + 0.1 * k for k in range(41)]
    accum = [0.0] * len(zs)
    for _ in range(n_trials_s):
        r_val = 0.0
        s_val = 0.0
        for aj, bj in zip(a_vec, b_vec):
            if rng.getrandbits(1):
                r_val += aj
                s_val += bj
            else:
                r_val -= aj
                s_val -= bj
        for idx, z in enumerate(zs):
            if r_val <= z:
                accum[idx] += s_val
    sup_val = max(abs(a_sum / n_trials_s) for a_sum in accum)
    assert sup_val < 0.08
    print(
        f"  Lemma 6.1 sign test (n={dim_s}, a.b=0, 41 thresholds): max_z |E[S 1_{{R<=z}}]| = {sup_val:.5f} "
        f"<< l^2/sqrt(n) = {ell_s**2/math.sqrt(dim_s):.4f}"
    )

    # Full-chord 6th-moment drift Eq. (37) on [-1, 1]^n (21 sampled positions per chord)
    for dim, n_chords in ((200, 60), (600, 30)):
        min_quad = math.inf
        for _ in range(n_chords):
            x = [rng.uniform(-1.0, 1.0) for _ in range(dim)]
            r2 = sum(xi * xi for xi in x) / dim
            if r2 < 0.25:
                x = [max(-0.99, min(0.99, 1.5 * xi)) for xi in x]
                r2 = sum(xi * xi for xi in x) / dim
            r6 = sum(xi ** 6 for xi in x) / dim
            w_vec = [xi ** 5 - (r6 / r2) * xi for xi in x]
            u = [rng.gauss(0.0, 1.0) for _ in range(dim)]
            nu = math.sqrt(sum(ui * ui for ui in u))
            u = [ui / nu for ui in u]

            a_plus = math.inf
            a_minus = math.inf
            for xi, ui in zip(x, u):
                if ui > 0.0:
                    a_plus = min(a_plus, (1.0 - xi) / ui)
                    a_minus = min(a_minus, (1.0 + xi) / ui)
                elif ui < 0.0:
                    a_plus = min(a_plus, (-1.0 - xi) / ui)
                    a_minus = min(a_minus, (1.0 - xi) / (-ui))

            def f6(pt: list[float]) -> float:
                e_avg = sum(v * v for v in pt) / dim
                denom = max(0.125, e_avg)
                return sum(v ** 6 for v in pt) / (denom ** 3)

            f6_x = f6(x)
            lin = (6.0 / (r2 ** 3)) * sum(wi * ui for wi, ui in zip(w_vec, u))
            for k_pt in range(21):
                t_val = -a_minus + (a_plus + a_minus) * (k_pt / 20.0)
                if abs(t_val) < 1e-6:
                    continue
                x_new = [xi + t_val * ui for xi, ui in zip(x, u)]
                diff = f6(x_new) - f6_x - lin * t_val
                min_quad = min(min_quad, diff / (t_val * t_val))

        assert min_quad > 0.5, f"dim={dim}, min_quad={min_quad}"
        print(
            f"  Lemma 6.4 6th-moment drift (n={dim}, {n_chords} chords x 21 sampled pts): "
            f"min quad coeff = {min_quad:.4f} > 3/16 = 0.1875"
        )
    print("  PASS")


# ---------------------------------------------------------------------------
# Suite 7: Theorem 3 reverse-KL two-marginal chain rule identity Eq. (40)
# ---------------------------------------------------------------------------

def _xlogx(p: float, q: float) -> float:
    if p <= 0.0:
        return 0.0
    return p * math.log(p / q)


def check_theorem3_kl_chain_rule(rng: random.Random) -> None:
    print("\n=== [7/8] Theorem 3 (Lemma 6.6(1)): Two-marginal KL identity Eq. (40) & convexity finiteness ===")
    max_err = 0.0
    max_chain_err = 0.0
    trials = 0
    sparse_trials = 0

    def verify_instance(nu: list[float], mu: list[list[float]]) -> None:
        nonlocal max_err, max_chain_err
        m_size = len(nu)
        mu1 = [sum(row) for row in mu]
        mu2 = [sum(mu[i][j] for i in range(m_size)) for j in range(m_size)]

        # Conditional KL costs A = E_X[D(mu(.|X)||nu)], B = E_Y[D(mu(.|Y)||nu)]
        kl_y_given_x = sum(
            _xlogx(mu[i][j], mu1[i] * nu[j])
            for i in range(m_size)
            if mu1[i] > 0.0
            for j in range(m_size)
        )
        kl_x_given_y = sum(
            _xlogx(mu[i][j], mu2[j] * nu[i])
            for i in range(m_size)
            for j in range(m_size)
            if mu2[j] > 0.0
        )
        kl_mu1 = sum(_xlogx(mu1[i], nu[i]) for i in range(m_size))
        kl_mu2 = sum(_xlogx(mu2[j], nu[j]) for j in range(m_size))
        kl_prod = sum(
            _xlogx(mu[i][j], nu[i] * nu[j])
            for i in range(m_size)
            for j in range(m_size)
        )
        mi = sum(
            _xlogx(mu[i][j], mu1[i] * mu2[j])
            for i in range(m_size)
            for j in range(m_size)
            if mu[i][j] > 0.0
        )

        # Repaired Lemma 6.6(1) proof chain on standard Borel (finite) spaces:
        # 1) Convexity: D(mu1||nu) <= B and D(mu2||nu) <= A
        assert kl_mu1 <= kl_x_given_y + 1e-12
        assert kl_mu2 <= kl_y_given_x + 1e-12
        # 2) Chain rule: D(mu||nu x nu) = D(mu1||nu) + A = D(mu2||nu) + B
        max_chain_err = max(
            max_chain_err,
            abs(kl_prod - (kl_mu1 + kl_y_given_x)),
            abs(kl_prod - (kl_mu2 + kl_x_given_y)),
        )
        # 3) Finiteness sandwich: max(A, B) <= D(mu||nu x nu) <= A + B
        assert kl_prod >= max(kl_y_given_x, kl_x_given_y) - 1e-12
        assert kl_prod <= kl_y_given_x + kl_x_given_y + 1e-12
        # 4) Exact two-marginal identity Eq. (40)
        err = abs((kl_y_given_x + kl_x_given_y) - (kl_prod + mi))
        max_err = max(max_err, err)
        assert mi >= -1e-12

    for m_size in (3, 5, 10):
        for _ in range(200):
            nu_raw = [rng.expovariate(1.0) for _ in range(m_size)]
            s_nu = sum(nu_raw)
            nu = [v / s_nu for v in nu_raw]

            mu_raw = [[rng.expovariate(1.0) for _ in range(m_size)] for _ in range(m_size)]
            s_mu = sum(sum(row) for row in mu_raw)
            mu = [[v / s_mu for v in row] for row in mu_raw]
            verify_instance(nu, mu)
            trials += 1

        # Regression checks: sparse / zero-cell / diagonal couplings with mu << nu x nu
        for mode in range(50):
            nu_raw = [rng.expovariate(1.0) for _ in range(m_size)]
            s_nu = sum(nu_raw)
            nu = [v / s_nu for v in nu_raw]
            if mode % 3 == 0:
                # Diagonal coupling X = Y on finite standard Borel space (finite KL, unlike non-Borel counterexample)
                diag = [rng.expovariate(1.0) for _ in range(m_size)]
                s_d = sum(diag)
                mu = [[diag[i] / s_d if i == j else 0.0 for j in range(m_size)] for i in range(m_size)]
            else:
                # Sparse support with zero rows/cells
                mu_raw = [
                    [rng.expovariate(1.0) if rng.random() < 0.4 else 0.0 for _ in range(m_size)]
                    for _ in range(m_size)
                ]
                if sum(sum(row) for row in mu_raw) == 0.0:
                    mu_raw[0][0] = 1.0
                s_mu = sum(sum(row) for row in mu_raw)
                mu = [[v / s_mu for v in row] for row in mu_raw]
            verify_instance(nu, mu)
            sparse_trials += 1

    assert max_err < 1e-12 and max_chain_err < 1e-12
    print(
        f"  Checked Eq. (40) + convexity/chain-rule finiteness across {trials} dense + {sparse_trials} "
        f"sparse/diagonal trials; max identity err = {max_err:.2e}, max chain err = {max_chain_err:.2e}."
    )
    print("  PASS")


# ---------------------------------------------------------------------------
# Suite 8: Theorem 3 antisymmetric Hellinger-KL inequality Eq. (41)
# ---------------------------------------------------------------------------

def check_theorem3_antisymmetric_hellinger_kl(rng: random.Random) -> None:
    print("\n=== [8/8] Theorem 3 (Lemma 6.6(2)): Bounded antisymmetric Hellinger-KL inequality Eq. (41) ===")

    # Elementary inequality 2(u - sqrt(u)) <= u log u for all u >= 0 (including u = 0)
    for k_u in range(0, 2001):
        u_val = k_u / 100.0
        rhs_u = 0.0 if u_val == 0.0 else u_val * math.log(u_val)
        assert 2.0 * (u_val - math.sqrt(u_val)) <= rhs_u + 1e-12

    max_ratio = 0.0
    tested = 0
    zero_cell_tested = 0

    def check_kl_ineq(rho: list[list[float]], mu: list[list[float]], g_anti: list[list[float]]) -> None:
        nonlocal max_ratio, tested
        m_size = len(rho)
        lhs = sum(g_anti[i][j] * mu[i][j] for i in range(m_size) for j in range(m_size))
        if lhs <= 0.0:
            tested += 1
            return
        g_pos2 = sum(
            (max(g_anti[i][j], 0.0) ** 2) * mu[i][j]
            for i in range(m_size)
            for j in range(m_size)
        )
        kl = sum(
            _xlogx(mu[i][j], rho[i][j])
            for i in range(m_size)
            for j in range(m_size)
        )
        assert math.isfinite(kl)
        rhs = 4.0 * math.sqrt(g_pos2 * kl)
        ratio = lhs / rhs if rhs > 0.0 else 0.0
        max_ratio = max(max_ratio, ratio)
        assert lhs <= rhs + 1e-12, f"Violation: {lhs} > {rhs}"
        tested += 1

    for m_size in (3, 6, 12):
        for _ in range(500):
            r = [[rng.expovariate(1.0) for _ in range(m_size)] for _ in range(m_size)]
            rho = [[0.5 * (r[i][j] + r[j][i]) for j in range(m_size)] for i in range(m_size)]
            s_rho = sum(sum(row) for row in rho)
            rho = [[v / s_rho for v in row] for row in rho]

            mu_raw = [[rng.expovariate(1.0) ** 2 for _ in range(m_size)] for _ in range(m_size)]
            s_mu = sum(sum(row) for row in mu_raw)
            mu = [[v / s_mu for v in row] for row in mu_raw]

            g_raw = [[rng.gauss(0.0, 1.0) for _ in range(m_size)] for _ in range(m_size)]
            g_anti = [[g_raw[i][j] - g_raw[j][i] for j in range(m_size)] for i in range(m_size)]
            check_kl_ineq(rho, mu, g_anti)

        # Regression checks with zero-density cells (f = 0 on subset of support, finite KL)
        for _ in range(50):
            r = [[rng.expovariate(1.0) for _ in range(m_size)] for _ in range(m_size)]
            rho = [[0.5 * (r[i][j] + r[j][i]) for j in range(m_size)] for i in range(m_size)]
            s_rho = sum(sum(row) for row in rho)
            rho = [[v / s_rho for v in row] for row in rho]

            mu_raw = [
                [rng.expovariate(1.0) if rng.random() < 0.5 else 0.0 for _ in range(m_size)]
                for _ in range(m_size)
            ]
            if sum(sum(row) for row in mu_raw) == 0.0:
                mu_raw[0][1 % m_size] = 1.0
            s_mu = sum(sum(row) for row in mu_raw)
            mu = [[v / s_mu for v in row] for row in mu_raw]

            g_raw = [[rng.gauss(0.0, 1.0) for _ in range(m_size)] for _ in range(m_size)]
            g_anti = [[g_raw[i][j] - g_raw[j][i] for j in range(m_size)] for i in range(m_size)]
            check_kl_ineq(rho, mu, g_anti)
            zero_cell_tested += 1

    # Cube heat-bath chord regression checks: compact chord L_i in [-1, 1]^n (standard Borel),
    # bounded antisymmetric g(x,y) = E(x) - E(y) (|g| <= n), swap-invariant rho = nu_i x nu_i, finite KL
    gl_x, gl_w = gauss_legendre(24)
    n_cube = 20
    chord_trials = 0
    max_chord_ratio = 0.0
    for _ in range(40):
        x = [rng.uniform(-0.95, 0.95) for _ in range(n_cube)]
        u = [rng.gauss(0.0, 1.0) for _ in range(n_cube)]
        nu_norm = math.sqrt(sum(ui * ui for ui in u))
        u = [ui / nu_norm for ui in u]
        a_plus = math.inf
        a_minus = math.inf
        for xi, ui in zip(x, u):
            if ui > 0.0:
                a_plus = min(a_plus, (1.0 - xi) / ui)
                a_minus = min(a_minus, (1.0 + xi) / ui)
            elif ui < 0.0:
                a_plus = min(a_plus, (-1.0 - xi) / ui)
                a_minus = min(a_minus, (1.0 - xi) / (-ui))
        half = 0.5 * (a_plus + a_minus)
        mid = 0.5 * (a_plus - a_minus)
        ts = [mid + half * gx for gx in gl_x]
        energies = [sum((xi + tv * ui) ** 2 for xi, ui in zip(x, u)) for tv in ts]
        beta = rng.uniform(0.0, 8.0)
        lws = [-0.5 * beta * ev for ev in energies]
        m_lw = max(lws)
        nu_raw = [gw * math.exp(lw - m_lw) for gw, lw in zip(gl_w, lws)]
        s_nu = sum(nu_raw)
        nu_c = [v / s_nu for v in nu_raw]
        m_c = len(nu_c)
        rho_c = [[nu_c[i] * nu_c[j] for j in range(m_c)] for i in range(m_c)]

        # Energy-drop biased joint chord law mu << nu_c x nu_c (including truncated support on drops)
        tilt = rng.uniform(0.2, 1.5)
        g_c = [[energies[i] - energies[j] for j in range(m_c)] for i in range(m_c)]
        for i in range(m_c):
            for j in range(m_c):
                assert abs(g_c[i][j]) <= n_cube + 1e-12
                assert abs(g_c[i][j] + g_c[j][i]) < 1e-12
        mu_raw = [
            [
                rho_c[i][j] * math.exp(tilt * max(g_c[i][j], -2.0)) if (i + j) % 5 != 0 else 0.0
                for j in range(m_c)
            ]
            for i in range(m_c)
        ]
        s_mu = sum(sum(row) for row in mu_raw)
        mu_c = [[v / s_mu for v in row] for row in mu_raw]

        lhs = sum(g_c[i][j] * mu_c[i][j] for i in range(m_c) for j in range(m_c))
        if lhs > 0.0:
            g_pos2 = sum((max(g_c[i][j], 0.0) ** 2) * mu_c[i][j] for i in range(m_c) for j in range(m_c))
            kl = sum(_xlogx(mu_c[i][j], rho_c[i][j]) for i in range(m_c) for j in range(m_c))
            rhs = 4.0 * math.sqrt(g_pos2 * kl)
            assert lhs <= rhs + 1e-12
            max_chord_ratio = max(max_chord_ratio, lhs / rhs)
        chord_trials += 1

    print(
        f"  Checked Eq. (41) across {tested} discrete trials ({zero_cell_tested} with f=0 cells) "
        f"and {chord_trials} cube heat-bath chords; max lhs/rhs = {max(max_ratio, max_chord_ratio):.6f} <= 1.0."
    )
    print("  PASS")


def main() -> None:
    rng = random.Random(20261223)
    check_elementary_and_algebraic(rng)
    check_two_block_volume_identity(rng)
    check_radial_ellipsoid_and_mixed_integral()
    check_adaptive_tree_exact(rng)
    check_theorem2_ellipsoid_moments()
    check_theorem3_sign_and_drift(rng)
    check_theorem3_kl_chain_rule(rng)
    check_theorem3_antisymmetric_hellinger_kl(rng)
    print("\nALL SELECTED NUMERICAL CHECKS PASSED (8/8 suites).")


if __name__ == "__main__":
    main()

"""Finite centered two-sheet transfer for the SI pressure reference, with dyadic bounds."""

from fractions import Fraction as F
import argparse

from finite_pressure_winding import I, SCALE, enclosure as box, packet, radial, shown


def pressure_parameters():
    b = F(999, 1000)
    pressure = 2 * 10**20 * 10**4 * F("1.602176634e-19")
    beta_lo, beta_hi = [2*mu*pressure/25 for mu in
                        (F("1.256637060e-6"), F("1.256637063e-6"))]

    def beta(d):
        return 10*d*(1/(b-d)**2-1/b**2)

    def bracket(target):
        left, right = F(0), F(1, 8)
        assert beta(left) < target < beta(right)
        for _ in range(55):
            mid = (left + right)/2
            if beta(mid) <= target:
                left = mid
            else:
                right = mid
        return left, right

    d_lo, d_hi = bracket(beta_lo)[0], bracket(beta_hi)[1]
    # Coarsen to rational decimals to keep the existing Bessel power series fast.
    scale = 10**13
    d_lo = F((d_lo*scale).__floor__(), scale)
    d_hi = F((d_hi*scale).__ceil__(), scale)
    assert beta(d_lo) <= beta_lo <= beta_hi <= beta(d_hi)
    return b-d_hi, b-d_lo, b, box(10*d_lo,10*d_hi)


def radial_transfer(j, n, r0, r1):
    """Enclose the fundamental matrix in the state (u,r u'/n)."""
    one, zero = box(1), box(0)
    x = (r1-r0)/r0
    if not (0 <= x.lo <= x.hi <= box(F(1,20)).lo and
            0 < r0.lo <= r0.hi <= SCALE and 1 <= j <= n <= 26):
        raise ValueError("outside the analytic tail certificate")
    nr2 = r0.square().times_nonnegative_integer(n*n)
    jm = box(j*j)
    p = (jm+nr2)/box(n)
    q = nr2.times_nonnegative_integer(2)/box(n)
    s = nr2/box(n)
    error = box(-F(1,2**185), F(1,2**185))
    columns = []
    for u0, v0 in ((one,zero),(zero,one)):
        a_prev, a_prev2 = zero, zero
        u, v = u0, v0
        u_coeffs, v_coeffs = [u], [v]
        for ell in range(95):
            u_new = (v.times_nonnegative_integer(n)-u.times_nonnegative_integer(ell))/box(ell+1)
            v_new = (p*u+q*a_prev+s*a_prev2-v.times_nonnegative_integer(ell))/box(ell+1)
            a_prev2, a_prev = a_prev, u
            u, v = u_new, v_new
            u_coeffs.append(u)
            v_coeffs.append(v)
        def evaluate(coeffs):
            total = zero
            for c in reversed(coeffs):
                total = total*x+c
            return total+error
        columns.append((evaluate(u_coeffs), evaluate(v_coeffs)))
    (aa,ca),(ab,cb) = columns
    determinant = aa*cb-ab*ca
    if not determinant.lo <= SCALE <= determinant.hi:
        raise ValueError("unit Wronskian lost")
    return aa,ab,ca,cb


def apply_matrix(mat,u,v):
    a,b,c,d = mat
    return a*u+b*v,c*u+d*v


def mode_transfer(j,n,a_lo,a_hi,b,k2):
    a = box(a_lo,a_hi)
    b_box = box(b)
    ul, dl = radial(j,n,a_lo)
    uh, dh = radial(j,n,a_hi)
    u, du = I(ul.lo,uh.hi), I(dl.lo,dh.hi)
    va = du/box(n)
    w = a.square()/box(j)*(box(n)*u-k2*va/(a.square()*a))
    v = box(j)*k2*va/(a*box(n))
    if min(w.lo,v.lo) <= 0:
        raise ValueError("inner pressure correction not positive")
    mat = radial_transfer(j,n,a,b_box)
    w,v = apply_matrix(mat,w,v)
    vb = box(n*b)*v/(box(j)*k2)
    out = (box(F(j,b*b))*w+k2*vb/box(b**3))/box(n)
    outer = radial_transfer(j,n,b_box,box(1))
    _,vout = apply_matrix(outer,out,b_box*vb)
    if vout.lo <= 0:
        raise ValueError("outer transfer denominator not positive")
    du_wall = radial(j,n,F(1))[1]
    direct = du_wall/(box(n)*vout)

    # Independent variational solve in the two interface displacements.
    # Convert the lower-left entries to the unscaled state (u,r u').
    am,_,cm,dm = mat
    _,_,co,do = outer
    cm,co = box(n)*cm,box(n)*co
    l11 = a*box(n*n)*u/du+k2/a.square()*(box(j*j)*dm/cm-box(1))
    l22 = box((b*n)**2)*do/co+k2/box(b*b)*(box(j*j)*am/cm+box(1))
    coupling = box(j*j)*k2/(a*b_box*cm)
    det = l11*l22-coupling.square()
    if det.lo <= 0:
        raise ValueError("variational determinant unresolved")
    energetic = box(n*n*b)*du_wall*coupling/(du*co*det)
    return I(max(direct.lo,energetic.lo), min(direct.hi,energetic.hi))


def main():
    a_lo,a_hi,b,k2 = pressure_parameters()
    print("core radius", shown(box(a_lo,a_hi),12), "K^2", shown(k2,12))
    f,_ = packet.device_coefficients()
    t = {key: mode_transfer(*key,a_lo,a_hi,b,k2) for key in f}
    core = {key:c*t[key] for key,c in f.items()}
    print("transmission range",shown(I(min(v.lo for v in t.values()),max(v.hi for v in t.values())),10))
    radii = (F(1,2),F(17,32),F(47,64),F(3,4),F(49,64),F(25,32),F(13,16))
    rotations = {}
    for r in radii:
        assert r<a_lo
        rotations[r] = box(packet.LENGTH)*packet.averaged_twist(core,r)
        print("rotation",r,shown(rotations[r],6))
    for preceding,left,right,den in ((F(47,64),F(3,4),F(49,64),8),
                                    (F(49,64),F(25,32),F(13,16),2)):
        target = box(F(2,den**2))
        assert 0 < rotations[left].lo and rotations[left].square().hi < target.lo
        assert target.hi < rotations[right].square().lo
        slope = (rotations[left]-rotations[preceding])/box((left**2-preceding**2)/2)
        assert slope.lo > 0
        print("backward secant at",left,shown(slope,6))
    assert rotations[F(17,32)].hi < box(F(261,10**6)).lo

    radial_gradient = box(0)
    strength = box(0)
    for (j,n),v in core.items():
        u,du = radial(j,n,F(1,2))
        radial_gradient -= box(n)*du*v
        strength -= box(n)*u*v
    print("f_z at probe",shown(strength,9))
    print("partial_r f_z at probe",shown(radial_gradient,9))
    assert box(F(1886,10000)).hi < radial_gradient.lo
    assert radial_gradient.hi < box(F(1896,10000)).lo
    assert k2.hi < box(a_lo**4/b**2).lo
    return rotations,radial_gradient,t


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compare-impedance",action="store_true",
                        help="compare every coefficient with the independent Robin checker")
    args = parser.parse_args()
    _,_,computed = main()
    if args.compare_impedance:
        from nominal_eccentric import infer_delta, response
        d_lower,d_upper = infer_delta()
        for mode,direct in computed.items():
            other = response(*mode,d_lower,d_upper)[-1]
            assert other.lo <= direct.lo <= direct.hi <= other.hi, mode
        print("Independent Robin enclosures contain all",len(computed),"shooting intervals.")

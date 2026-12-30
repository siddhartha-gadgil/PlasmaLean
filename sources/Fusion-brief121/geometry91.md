# Design a winding for two spatial requirements

Seek a region of transverse field to bear a pressure load and an elliptic return in the same winding field. The torque estimate requires control of even small angular oscillations. This is a principal-turn comparison, before the actual series connections and machine response.

## 1. The paths

Use fifty nonplanar packs in five families of ten. Each has 108 turns. For $j=0,\ldots,49$ put $\theta_j=(2j+1)\pi/50$, $t\in[0,2\pi]$ and use cylindrical unit vectors at $\phi=\theta_j+\Delta_j(t)$,
$$
 \begin{aligned}
  Y&=(5+r\cos t)e_R+u e_\phi+r\sin t\,e_Z,\\
  r&=1.64+.012a,\qquad u=.014b,\qquad
   a=-11,-9,\ldots,11,\quad b=-8,-6,\ldots,8 .
 \end{aligned}
$$
Lengths are metres. Let $d_k,g_k,h_k$ be the three rows of [coefficients](kinetic91/turns.dat) starting at $k=0$. Use
$$
 \Delta_j=\sum_{k=0}^6\left[
       (d_k+\cos(10\theta_j)g_k)\sin kt+
        \sin(10\theta_j)h_k\cos kt\right]
             +10^{-9}\cos(5\theta_j)\sin 2t .
$$
Take $-11600$ A in the indicated orientation. Use five rotations and the reversing half-turn about the first horizontal axis. The small fifth harmonic retains the five-period nominal pattern. Smooth each line current radially by nonnegative unit mass supported within 5.85 mm. This preserves field and derivatives on the search regions by harmonicity. Use twenty planar packs at zero through current with radius $2.06+.012a$ and $u=.012b$ for both indices from $-5$ to $5$ in steps of two, and angles $(2j+1)\pi/20$. Keep the actual circuits and all returns in the physical problem.

The modes were designed jointly. Two mean modes position the return and suppress a symmetric part of its transverse derivative. A third supplies a one-sided vertical field. Rotating modes control twist while reducing force variation over the pressure region. The design fits only located a trial. The checks use the decimal coefficients and all active turns.

## 2. Clearance of the bare jackets

The [checker](kinetic91/axis91.py) gives
$$
       |\Delta'_j|<.26,\qquad
       (5/1.508+\cos t)|\Delta'_j|<.83 .
$$
Use 600 equally spaced angles and Bernstein's inequality on each polynomial, of degree at most six or seven respectively. The maximum is at most the grid maximum divided by $1-\pi\,{\rm degree}/600$. Adjacent pack gap at equal parameter is above $.094$ rad including between samples. The offset $u$ changes the actual radius from $R=5+r\cos t$ by at most $.00195$ m and azimuth by at most $.035$ rad.

If two bare 16 mm square jackets intersect the central points have distance below $.02263$ m. Their distance in uncorrected $(R,Z)$ is then at most $.02458$ m because the radius offsets are nonnegative. Thus the shorter parameter difference is below $.01632$ rad by the chord formula. Their actual azimuth difference is below $.0071$ rad. This excludes distinct packs by the gap, even allowing both lateral offsets and the parameter change. Different types of packs are separated by their meridional ranges. Within a planar pack the ordinary orthogonal radial and lateral separations of at least $.024$ m suffice.

Within a nonplanar pack project the chord on the first $e_\phi$. Since $|\delta\phi|<.26(.01632)$, $|\delta u|\le .02263+6.78|\delta\phi|+.112(\delta\phi)^2/2<.056$. Thus $|\delta u|\le .028$. The radius offset $\sqrt{R^2+u^2}-R$ changes by at most $.112(.028)/3.228+.001(.02458)<.0011$. Hence the uncorrected meridional chord is below $.02373$ m. This excludes distinct $r$.

## 3. Square orientation and scope

Use the unit normal obtained by projecting $N=\cos t\,e_R+\sin t\,e_Z$ orthogonally off the tangent, and the complementary normal as the square axes. The first normal differs from $N$ in norm by less than $.021$, since the tangent component of $N$ is at most $.112(.26)/(1.508-.112(.26))$. At the second point the first normal is within $.043$ of the original $N$ by angular and parameter variation. Projection into $N^\perp$ gives a chord of length at most $2(.008)(1+.043)<.0167$ m if the jackets meet.

Here $|\delta u|=.028$ m for distinct turns. Put $s=r|\delta t|$. Projection on $-\sin t\,e_R+\cos t\,e_Z$ has magnitude at least $s-.00056$, by the sine remainder and the rotation error $.112|\delta\phi|+6.78(\delta\phi)^2/2$. Projection on $e_\phi$ has magnitude at least $.028-.84s-.000002$ by the second slope bound with the change in radius along the short arc included. Thus the norm is at least
$$
        .028/\sqrt{1+.84^2}-.00056-.000002>.0208
$$
using the positive parts of each bound. This excludes intersection. For one turn speed exceeds 1.47 and acceleration is below 16 by differentiating twice with $|\Delta''|\le6(.26)$. A point in both normal disks would give two stationary points of squared distance. Between the two parameters its distance to the curve is at most $.01132+4.16(.01632)$. The second derivative of half the squared distance is strictly positive there, excluding self-overlap. The planar circles have the same property directly.

These estimates concern bare jackets only. Their envelope has radius below 7.14 m and height below 4.3 m. The physical pack needs the full stack, insulation, case, bend, twist and support checks at load. Closing each turn separately is a mathematical comparison. Series connections, bridges, leads, joints, currents, pose, cooldown, cryostat, shields, cooling, winding peak field, power, quench and thermal protection have not been qualified.

## 4. Check the integrated field

Use the [field verifier](kinetic91/field.py), [ring summation](kinetic83/ring.cpp) and formulas of fields83 §1 with $V=Y'$ and only the nonplanar sum. For $L=X-Y$ and $s=L\cdot L$, the field kernel and derivative on a unit vector $e$ are
$$
         (V\times L)s^{-3/2},\qquad
    (V\times e)s^{-3/2}-3(L\cdot e)(V\times L)s^{-5/2}.
$$
The sum of the absolute prefactors on the angular means before the common permeability factor is below 40. For either observation region $|(R-5,Z)|<.53$ m so real separation is above $.97$ m. No smoothing correction enters.

For complex turn angle of imaginary part at most $.14$, let $z_k$ be the norm of the pair of coefficients of harmonic $k$ of $\Delta_j$. Use the sums
$$
 u_1=\sum z_k(\cosh(.14 k)-1),\quad u_2=\sum z_k\sinh(.14 k),
 \quad w=\sum k z_k\cosh(.14 k).
$$
They bound real angle change, imaginary angle and derivative respectively. The real and imaginary displacement bounds of fields83 §2 with radius $1.78$ in place of $1.81$ are
$$
 \begin{aligned}
 e&=1.78(\cosh(.14)-1)+7(u_1+\cosh u_2-1)
              +1.78\sinh(.14)\sinh u_2,\\
 i&=1.78\sinh(.14)\cosh u_2+7\sinh u_2 .
 \end{aligned}
$$
The checked bounds are $u_2<.06,w<.40,i<.61, (.97-e)^2-i^2>.33$. Hence $\Re s>.33$ on the strip, $\|V\|<5$, $\|L\|^2/|s|\le1+2i^2/.33$. Absolute kernel bounds 130 and 3000 suffice. Integrating on each translated contour and summing multiples of the node count $m$ bounds the trapezoidal error by the kernel bound times $2/(\exp(.14m)-1)$. We use 352 nodes for axis91 and 236 for volume91.

## 5. Floating-point and interval errors

Use the two round-to-nearest environments and the error argument of fields83 §§4–5 with the following constants. The geometry and observation trigonometric inputs are computed in Arb, then checked for absolute conversion error. For the axis use the 64-bit significand, for the pressure disk the 53-bit one. Before final kernel evaluation upper bounds on the errors in $L,V$ in these two cases are respectively
$$
       (1.5\,10^{-17},2\,10^{-17}),\qquad
       (10^{-14},4\,10^{-15}).
$$
For detail the turn data use 64-bit operations before casting. Each angular factor, derivative of the azimuth, $r$ and $u$ has input error below $1.5\,10^{-19}$. The radius and height formulas then cost below $1.2\,10^{-18}$ each by the unit roundoff $2^{-64}$. The horizontal coordinates cost below $3.8\,10^{-18}$ each, and the tangent components below $6\,10^{-18}$ each using $|w|<.40$. Include the actual observation input and the subtraction. For the shorter significand also allow the final $2^{-53}$ relative casts.

For $u$ the chosen unit roundoff put $\gamma=(m+350)u/(1-(m+350)u)$. Let $T_i$ be the computed average of $|L|^{-i}$ inflated by 1.001, $i=2,3,4$. This covers its rounding and input changes along the perturbation segment by the distance lower. With the respective input errors $\delta_L,\delta_V$, before the prefactor and contour errors add
$$
 \begin{aligned}
  &(3\delta_V+6\gamma)T_2+13\delta_L T_3,\\
  &(5\delta_V+23\gamma)T_3+130\delta_L T_4 .
 \end{aligned}
$$
Indeed differentiating the spatial kernel gives operator bound $2|V|/|L|^3$ and differentiating again costs at most $24|V|/|L|^4$. For arithmetic error take absolute products before subtracting, with real speed below 4.16. The cross-product component costs at most $|V||L|$ and the two derivative terms together at most $4|V|/|L|^3$. The positive squared-distance sum has relative error below $5u$, reciprocal and square root below $8u$ and their product below $16u$. The absolute expansion for either integrand uses fewer than 60 roundoff factors including reused powers. Add through one turn, 108 turns and 50 packs in that order. Small absolute underflow is covered by the added $10^{-240}$. The remaining rotations, normalization and inequalities use outward arithmetic.

# Peak field through all 6,120 principal turns

We keep the five-family geometry and both hot starts of cycle 103. The same field that gives the axis can be bounded through the volume currents, including their self fields.

## 1. A global upper and a failure mode

The winding contribution is below **5.60 T everywhere** under each of two error models below. This includes the full main current box of geometry103 and a common additional 5 mm translation. For the axis we also increase the tolerance on an independent collection of paired shape modes by a factor of 70. See [axis104](axis104.md). The fixed equipment screen bounds the **actual total** winding field. The remaining field from the plasma, links, returns, trims, controls, magnetic materials, redistributed cable currents and induction must be included with their signs on the same evolution.

Use exactly the centrelines, groups and currents of geometry103 §1. Model each current as a smooth radial convolution of a closed line with unit mass supported between $a=.0054$ m and $b=.00585$ m in radial distance. The radial probability per metre is at most $2/(b-a)$. For example mollify the uniform distribution on the middle three fifths with an even smooth probability supported in a tenth of the width. This is a bounded solenoidal volume current, with the same enclosed current. It fits the nominal square jacket and preserves the exterior field. Spherical averaging gives a computed cable distribution. Its physical realization and the contact and current sharing laws are open.

Concentrating the same current on a much smaller core has a rigorous failure threshold. On a planar section normal to an isolated regular turn with tube radius $r$, a circle enclosing the through-current and no competing current has maximum tangential winding field at least $\mu_0|I|/(2\pi r)$ by Ampère. At $r=.00038$ m the lowest active current already gives over 6 T. For actual use retain all other crossing currents and displacement. Exterior matching alone does not control this failure.

## 2. Which shape changes are covered

Uniformly for **independent** ordinary path perturbations of every turn the peak bound allows
$$
    |\delta Y|\le d=.00014,\quad |\delta Y'|\le .003,\quad
                       |\delta Y''|\le .10
$$
in numerical metres, with derivatives in the turn parameter. The alternative model allows independent displacements at most two micrometres with deformed speed at most 2.2 and no second derivative bound, covering the swept-area box of geometry103. Keep the same convolution after displacement. These are separate error sets. The peak result on the larger displacements is stronger than our axis result there, which requires pair cancellation. The permitted common translation can be applied last by invariance of the field maximum.

We first control the field of all nonplanar turns. A maximum occurs in the union of their current supports since the field is harmonic outside and decays at infinity. This argument applies to the field of that group alone. Add a separate global bound for the planar group at the end. At a point of the first union choose a corresponding turn. We need the nominal sum **excluding this one turn** at each point of its centreline, its spatial derivative and some absolute inverse moments. Biot–Savart of every other curve applies unhindered there.

Take $\mu_* =4\pi\,10^{-7}$ in SI, restoring a permeability variation of less than one part in ten thousand. Write $B,D B$ for the nominal sum and Cartesian derivative with the selected turn absent, and
$$
 S_j=\frac{\mu_*11600}{4\pi}\sum_{\rm others}\int |Y_i(t)-Y_k(v)|^{-j}\,dv .
$$
Fields and moments in this calculation use only the 5,400 active turns. The signed sums retain cancellation before bounding deformation and current errors. A triangle estimate on the entire field would lose the margin.

## 3. Distance estimates without sampling

Write $L$ for the chord, $D=|L|$, $h=2|\sin((v-t)/2)|$, $k$ for the smaller cyclic difference of the pack numbers. For different turns of one pack put $p=\sqrt{(r-r')^2+(u-u')^2}$ in the stack coordinates of geometry103. Bringing the two azimuthal frames together gives
$$
 D\ge\sqrt{p^2+(.868 h)^2}-6.14(.102)h>.69p .
$$
Indeed the azimuthal polynomial changes by at most $.102h$, with the second harmonic contributing twice its amplitude. In particular all these distances exceed .01656.

For distinct packs the gap at equal parameters before lateral corrections is at least
$$
        D_k=2\pi k/50-.10|\sin(\pi k/10)|.
$$
Both lateral changes together cost at most .058 radians. The unit azimuthal chord therefore has lower bound the positive part of $2\sin((D_k-.058)/2)-.102h$. Use the cylindrical chord identity, minimum radius 3.868 and a cost .00163 in meridional projection for the two nonnegative radius corrections. Minimizing the resulting quadratic in $h$ gives
$$
 D\ge\frac{2(3.868)(.868)\sin((D_k-.058)/2)}
                {\sqrt{.868^2+(3.868\cdot.102)^2}}-.00163 .
$$
At $k=1,2,3$–$5,6$–$25$ this exceeds .127, .47, .83, 2.08 respectively. The smaller-separation expressions in §3 are also useful in the complex continuation. All constants are checked in [peak104.py](kinetic104/peak104.py).

## 4. Source quadrature

Use equally spaced trapezoidal means times $2\pi$, and the field kernel and derivative of geometry91 §4. Continue the source angle vertically through strip width $s$. The comparison below is pointwise relative to the original separation at the real angle. The number of nodes $m$ varies by group.

| Group | $s$ | $m$ |
|:--|--:|--:|
| Same pack | $.4(.69)p$ | next power of two above $70/p$ |
| First neighbor | .051 | 512 |
| Second | .16 | 128 |
| Third to fifth | .28 | 64 |
| Remaining | .545 | 32 |

Set $l_j=.0008,.0502$ for $j=1,2$. With $u=\sum l_j(\cosh js-1)$, $v=\sum l_j\sinh js$, bounds on real and imaginary motion are
$$
 \begin{aligned}
 E&=1.14(\cosh s-1)+6.25(u+\cosh v-1)+1.14\sinh s\sinh v,\\
 A&=1.14\sinh s\cosh v+6.25\sinh v .
 \end{aligned}
$$
This uses the two rotations of geometry103 §5. For $L_c$ the complex separation and $z=L_c\cdot L_c$ without conjugation we obtain
$$
 \operatorname{Re}z\ge(D-E)^2-A^2>.30 D^2,\qquad
 \|L_c\|\le\sqrt{(D+E)^2+A^2}<1.8D .
$$
For the same pack it suffices to check the ratios at $D=.24,s=.096$ since $.69p<.24$ and both motion bounds divided by $s$ increase. The differentiated curve has complex speed below 4 by the explicit bound in the script. The alias multiplier $2/(e^{ms}-1)$ is always below $6\,10^{-8}$, even allowing $m\ge69/p$ for same-pack rounding.

## 5. Absolute errors for each selected point

Shift the Fourier coefficient integrals to the indicated lines, bounding each translated integrand by a multiple of the real inverse distance at the **same** angle. Integrate these bounds before summing all aliases and turns. For $S_j$ the multiple is $.30^{-j/2}$. For $B$ it is $4(1.8)/.30^{3/2}$ against $S_2$, for the derivative it is $4\sqrt3(1+3(1.8)^2/.30)/.30^{3/2}$ against $S_3$, using Frobenius norm. Including rounding the errors are respectively below
$$
           10^{-6}S_j,\qquad 4\,10^{-6}S_2,\qquad .00011 S_3 .
$$

The [sampler](kinetic104/geometry104.py) and [kernel](kinetic104/peak.cpp) use binary64, nearest rounding, separate products, standard square roots, no fast-math approximations. The trigonometric data and azimuth derivatives come from real balls checked to $2\,10^{-16}$ absolute. Radius and offset integer conversions divide by 1000. The displayed curve products of geometry103 give Euclidean position and velocity errors below $3\,10^{-14}$ each by the product rule. The resulting relative separation change is below $5\,10^{-12}$. The real kernel and first derivative vary by at most $2|Y'|/D^3$ and $6|Y'|/D^4$ per unit displacement by the Newton derivative bounds of geometry103 §7. This gives less than $10^{-9}$ in each indicated inverse moment unit.

Fewer than 12000 roundoff factors on any summand suffice, including squaring distance, inversion and reused powers as in geometry91 §5, 4096 nodes and 5399 outer additions in any reduction order. The product loss is below $2\,10^{-12}$. Absolute expanded component sums cost under 30 inverse moment units by $|Y'|<1.4$. Absolute underflow below $10^{-240}$ is harmless. Thus $10^{-8}$ in the respective units covers the arithmetic.

## 6. Move the observer around a whole turn

The centreline functions are analytic on $|\operatorname{Im} t|\le .075$. We prove relative bounds $\operatorname{Re} z>.30D^2$, $\|L_c\|<1.7D$ as in §4. For packs beyond the first neighbors keep the source fixed. For the first neighbors and the same pack, integrate at fixed **real angle difference** $v-t$ so both arguments continue together. This is an exact real change of variables before continuation. Keeping the nearest sources fixed would give a very narrow strip.

On this strip $|Y'|<2,|Y''|<3$ by the script. With source fixed, displacement costs below $1.4(.075)+1.5(.075)^2$ at distance above .47, sufficient. For both points moving, write $d_m$ for their meridional distance before lateral corrections. Then $d_m\le D+.00163$, $.868h\le d_m$. On first neighbors let $l$ be the unit chord of the uncorrected azimuths. It costs at most $(D+.224)/3.868$. Differentiating the common shift on the real line gives
$$
  |L'|\le d_m+1.132l+.102D+6.14(.203h+.0619)<6.5D .
$$
The first terms differentiate the poloidal circles, the rest rotate the horizontal vectors, with $.0619$ from the adjacent mismatch in the second harmonic. The linear change for imaginary shift is purely imaginary, and the remaining norm costs $3(.075)^2$. Relative to $D>.127$ this gives both required bounds, using $(1-e)^2-(.075(6.5)+e)^2>.30$ for $e=3(.075)^2/.127$.

## 7. Cancellation on adjacent strands

For two distinct members of the same pack, $d_m<1.10D$. At common imaginary shift $|s|\le.075$ their azimuths have imaginary parts below .009 and absolute first derivatives below .105. Differences of azimuths and of derivatives cost at most $.12h$ and $.237h$, by the first two harmonics. Indeed bound differences of each shifted trigonometric pair by its frequency times $h$ times the exponential of frequency times .075.

While $\|L_c\|\le1.30D$ we have
$$
 \|L'_c\|\le e^{.084}d_m +1.17(.12)h
                  +.105(1.30)D+6.25(.237)h<3.6D .
$$
The meridional tangent difference uses the common imaginary rotation of the original meridional chord in one azimuth frame. Changing that frame costs the second term by the derivative of the horizontal unit vector on the intervening straight angle segment. The last terms come from rotating both horizontal position vectors. Thus $\|L_c-L\|\le .075(3.6)D$ throughout by continuation. In particular $\operatorname{Re}z\ge(1-2(.075)(3.6))D^2$.

Consequently the supremum bounds on this strip for $S_j,B,D B$ are
$$
     .30^{-j/2}\sup S_j,\qquad 22\sup S_2,\qquad 700\sup S_3
$$
with suprema on the real line. Use the kernel estimates of §5 with speed two and ratio 1.7. All field components are Cartesian. No spatial symmetry of the changed currents is used in this continuation.

## 8. Continuous bounds from the centreline values

The nominal symmetry reduces to five packs of 108 observers each. Reversal uses $j\mapsto49-j$, $t\mapsto-t$, $u\mapsto-u$ in geometry103. For each observer take 256 samples of every centreline function. Write $M$ for its strip bound in §7. By Parseval on both edges, the sum of norms of modes $|k|\ge128$ is at most
$$
              g M,\qquad g=2e^{-.075(128)}/\sqrt{1-e^{-.15}} .
$$
Indeed use Cauchy–Schwarz after attaching the strip weights separately to each half. Trigonometric interpolation with even Nyquist cosine aliases each mode into one mode or a cosine of sup norm one. The exact interpolant therefore differs from the function by at most $2gM$.

For spacing $2\pi/2048$ evaluate this polynomial via the shifted cardinal weights $\sin(128t)\cot(t/2)/256$ with the limiting nodal values. Each absolute row sum is below five by the script. The norm maxima on the finer grid after using computed inputs are below
$$
  3.6,\quad 14.5,\quad 9.3,\quad55,\quad995
$$
in the order $B,D B,S_2,S_3,S_4$. For interpolation arithmetic add $10^{-7}$ to each. Indeed inputs are below 1100 per component, each cardinal conversion error below $2\,10^{-16}$ and 600 binary64 roundings cover the inner products and norms. Add five times each §5 sample error separately.

Inflate the corrected grid bounds by $1/(1-\pi^2/512)<1.02$ by Bernstein's second derivative argument as in geometry103, then add $2g M$. Solving first for the three real suprema in their own upper bounds and substituting gives
$$
      S_2<9.6,\quad S_3<57,\quad S_4<1030,\quad
                   |B|<3.84,\qquad \|D B\|<45 .
$$

## 9. Other turns at a point in the conductor

Take a point in the actual support of a nonplanar turn. Let $q=.00586+d$ and $m=q/.01656$. A nominal centreline point lies within $q$. For all the other nonplanar turns take the first-order Taylor expansion of the signed field about that point. Along the joining segment the separation from each element at fraction $s$ is at least $(1-sm)$ times the nominal value. The full remainder costs at most
$$
  6(1.4)S_4 q^2\int_0^1\frac{1-s}{(1-sm)^4}\,ds
       =1.4 S_4q^2\frac{3-2m}{(1-m)^2}.
$$
This uses the mixed real derivative bounds from geometry103. The current changes on the original paths cost at most $.001162(1.4) S_2/(1-m)^2$ at the evaluation point.

Next change the paths carrying those perturbed currents by the straight homotopy. Every source stays outside smoothing distance since $.01656-q-d>b$. The swept-area bound of geometry103 §8 at maximum speed 2.2 therefore applies with cost at most
$$
       2(2.2)d S_3(1.0012)/(1-(q+d)/.01656)^3 .
$$
Adding these to $3.84+45q$ yields below 4.581 T before restoring the common permeability multiplier. This is an upper on the whole nonplanar field **apart from** the conductor being evaluated. This step does not infer field variation in a cable by applying vacuum estimates through its own currents.

## 10. Inside the selected volume current

For the first shape model use its actual path, of speed between .85 and 1.4, acceleration below 3 by geometry103 and the new derivative bounds. Write $s$ for angular displacement from a nearest path point and $\rho\le b$ for that nearest distance. For the second model first evaluate the unchanged path at the actual point so $\rho\le .00586$. Write $v$ for speed at the nearest point. Here take $|s|\le.05$. Orthogonality and Taylor's theorem give squared distance at least
$$
   \rho^2+s^2((v-.075)^2-3\rho)\ge \rho^2+(.89vs)^2.
$$
The magnitude of the Biot numerator is below $(v+.15)\rho+2.1s^2$. Integrate the tangent difference using acceleration three. Smoothing replaces the inverse cube by enclosed probability times inverse cube, at most the inverse cube of the larger of $a$ and distance.

For the first numerator use
$$
 \int_{\mathbb R}\frac{\rho\,dx}{\max(a,\sqrt{\rho^2+x^2})^3}
                      \le 2.2/a .
$$
For $\rho\ge a$ the integral is $2/\rho$. Otherwise put $u=\sqrt{1-\rho^2/a^2}$. The integral times $a$ equals $2\sqrt{1-u^2}(u+1/(1+u))\le 2\sqrt{1-u^2}(1+u^2)<2.2$ by direct maximization. Thus the first contribution before the prefactor is below $2.2(1.18)/(.89a)$. The second uses just $\max(a,.75|s|)$ and is at most
$$
               4.2(1/3+\log(.75(.05)/a))/.75^3 .
$$

## 11. Complete the self estimate

For $.05\le |s|\le1$ the separation exceeds $.67|s|$ and for $1\le|s|\le\pi$ exceeds .81. Use the meridional chord $.868(2\sin(|s|/2))$ less $.00163+.00586+2d$. The remaining integral is at most $2.8(19/.67^2+2.142/.81^2)$. Together with §10, even multiplying by .001162 for the largest through-current prefactor including permeability, the self estimate is below .803 T.

For the second model it remains to move this one curve by two micrometres with no curvature control. Apply Stokes **after smoothing**. If $p(l)$ is enclosed probability at distance $l$, the regularized Newton kernel has radial derivative $p'/l^2-2p/l^3$ and tangential derivatives $p/l^3$. For the swept-area multiplier subtract its divergence times identity as in the curl of a cross product. The operator norm is bounded by
$$
           \max(2/a^3,2/((b-a)a^2))=2/((b-a)a^2) .
$$
Use this only over the .10 angular interval about the nominal nearest point. On the rest use $2/l^3$ with the same outer separations as above, keeping the homotopy displacement within the $2d$ allowance. Multiply by $.001162(2.2)(.000002)$ to obtain an additional cost below .09 T. The first model requires none of this addition.

## 12. Inactive planar groups and the total

At any point of space choose the nearest of the 36 nominal circles of each planar pack. Every other circle there is at distance at least .012 by the .024 pair separation. For a circle of radius $r$ at minimum distance $D$ the integrated inverse square costs at most $2\pi/(.012(4-.012))$ for $D\ge.012$. Indeed in coordinates about its axis with projected observer radius $s$ the denominator after integration is $D\sqrt{D^2+4rs}$. Use $s\ge r-D$ for $D\le r$ and $r\ge2$.

For the nearest circle with $D<.012$ use $2\sqrt{rs}\sin(|t|/2)\ge1.25|t|$ from the closest angle, $|t|\le\pi$. Smoothing bounds the kernel magnitude by $\max(a,1.25|t|-d)^{-2}$ even after motion. Integrate this bound to get $4/(1.25a)+2d/(1.25a^2)$. At larger $D$ the previous bound suffices with displacement inflation. With speed at most 2.2, the total planar contribution is below
$$
 20(5.01\,10^{-7})(2.2)\left[
 4/(1.25a)+2d/a^2+\frac{35(2\pi)}{.012(4-.012)(1-d/.012)^2}\right]<.117\ {\rm T}.
$$
Use the **unrounded** estimates in peak104.py, or sum $4.581(1.0001)+.803+.090+.117<5.60$ T. This gives a positive field allowance for the omitted components at the comparison currents. It certifies neither the installed turns nor the actual total peak after the missing fields are included.

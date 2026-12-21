# Exact first-order bounce cancellations by a rotating vacuum quadrupole

| Field | Value |
|---|---|
| ID | N-fast-rotation-action |
| Kind | Proof and construction |
| Addresses | Q-37(b), G-10, G-1 |
| Depends on | Circular vacuum axis with jets below. N-217 and N-220 for motivation. |
| Dependency requirement | Only the specified local jets enter the first variation. |
| Produces | Many exact cancellations in any interior height band |
| Difficulty | Moderate for first variation, finite radius open |
| Status | Proof-ready, informal |
| Lean evidence | None |
| Audit evidence | Not audited |
| Last updated | 2026-12-21 |

**Result.** For any fixed nonempty open interval of regular turning heights, for every finite count there is an analytic local vacuum field with at least that many exact zeros of the full transverse derivative of the one-way action on its circular axis. The derivative is uniformly small on compact interior bands. This does not imply omnigeneity at finite radius.

## Vacuum jets and first variation

Use cylindrical coordinates $(R,\phi,z)$, $x=R-1$, $b(\phi)=\beta-\cos\phi$, $\beta>1$. On the unit circle prescribe a vacuum potential with $\Phi_\phi=b$, $\Phi_R=\Phi_z=0$ and transverse Hessian in order $(R,z)$
$$
-b'I/2+bQ,\qquad Q=a\,U(n\phi+\pi/4)\operatorname{diag}(1,-1)U(n\phi+\pi/4)^T .
$$
Here $U$ is counterclockwise planar rotation, $n$ a positive integer, $0<a<n$. Thus $Q(0)$ has off-diagonal entries $+a$ and zero diagonal. The transverse trace is $-b'$ as required. To realize the jets write $\Phi=\beta\phi+P$ and prescribe $P=-\sin\phi,P_R,P_{RR}$ and $P_z,P_{zR}$ as radial jets of planar polynomials $p,q$ at $R=1$. For mode $j$ the basis $R^{|j|}e^{ij\phi}(R^2-1)^i$ for integer powers $i\ge0$ is Cartesian polynomial and triangular in jet order with nonzero diagonal (the exponential uses the imaginary unit). Extend by the finite sum
$$
P=\sum_{\ell\ge0}(-\Delta_{XY})^\ell
\left(\frac{z^{2\ell}}{(2\ell)!}p+\frac{z^{2\ell+1}}{(2\ell+1)!}q\right).
$$
Harmonicity supplies the remaining normal derivative.

Using $\phi$ as time gives $(R,z)'=R^2(\Phi_R,\Phi_z)/\Phi_\phi$. The linearized displacement $Z=\sqrt b(x,z)^T$ satisfies $Z'=QZ$. With $A=Q(0)-nU(\pi/2)$ and $\omega=\sqrt{n^2-a^2}$, its fundamental matrix at zero is
$$
M(\phi)=U(n\phi)(I\cos(\omega\phi)+A\sin(\omega\phi)/\omega)
$$
by $A^2=-\omega^2 I$. Put $k=n-\omega$, $h=2n-k$. For given $0<k<n$ choose $a=\sqrt{2nk-k^2}$. The multipliers are $\exp(\pm 2\pi i k)$.

Launch with $Z(0)=v$, fix $y=b(\theta)$ for $0<\theta<\pi$ and take the one-way action $\mathcal A=\int\sqrt{y-|\nabla\Phi|}\,dl$ between the continued turning points. Since the transverse first derivatives of the potential vanish identically on the circle, $|\nabla\Phi|=b(1-x)+O(|v|^2)$ and $dl/d\phi=1+x+O(|v|^2)$. Thus
$$
L=D_v\mathcal A(0,y)=\int_{-\theta}^{\theta}
\frac{2y-b}{2\sqrt b\sqrt{y-b}}e_1^TM(\phi)\,d\phi .
$$
Indeed the roots are simple. Factor the radicand into the product of endpoint distances and a positive analytic factor and map to a fixed interval. The coordinate-change term on differentiating is a total derivative with vanishing boundary values. This also gives real analyticity in regular heights. Changing section right multiplies the derivative by an invertible matrix.

## Cancellation on an arbitrary band

Write $d=\cos\phi-\cos\theta$, $G(t)=(1+t)/\sqrt{1-t}$ and
$$
I_\lambda=\int_0^\theta d^{-1/2}G(d/y)\cos(\lambda\phi)\,d\phi .
$$
The second component of $e_1^TM$ is odd. Its first component is $\cos(n\phi)\cos(\omega\phi)+r\sin(n\phi)\sin(\omega\phi)$ with $r=(n-a)/\omega$. Therefore exactly
$$
L=\frac{\sqrt y(1+r)}2 (I_k+\sqrt{k/h}\, I_h,\ 0)
$$
since $(1-r)/(1+r)=a/(n+\omega)=\sqrt{k/h}$.

Uniformly on compact interior angle bands,
$$
I_\lambda=\sqrt{\frac{\pi}{\lambda\sin\theta}}\cos(\lambda\theta-\pi/4)+O(\lambda^{-1}).
$$
To see this put $t=\theta-\phi$. The weight is $t^{-1/2}[(\sin\theta)^{-1/2}+O(t)]$ with smooth bracket. Subtract $(\sin\theta)^{-1/2}t^{-1/2}e^{-t}$ on the positive half-line, extending the original weight by zero for $t>\theta$. The remainder has uniformly bounded variation since its derivative near zero is $O(t^{-1/2})$ and its jump at $\theta$ is bounded. Its Fourier integral is $O(1/\lambda)$ by parts. The model integral is $\sqrt\pi(1+i\lambda)^{-1/2}$ before multiplying by $e^{i\lambda\theta}/\sqrt{\sin\theta}$ and taking real parts. Compare [DLMF §2.3(iv)](https://dlmf.nist.gov/2.3#iv).

Choose a nontrivial closed angle interval inside the requested height band via $y=\beta-\cos\theta$. Take $k=j+\sqrt2$ for large positive integer $j$, so the multiplier is Diophantine, and any integer $n\ge k^2$. The high-frequency term costs $O(\sqrt{k}/h)$ uniformly. At successive points $\theta=(m\pi+\pi/4)/k$ in the interval, $I_k$ has alternating signs with magnitude bounded below by a positive multiple of $k^{-1/2}$. The errors are smaller for large $k$. Continuity gives distinct exact zeros between successive points, at least $k$ times the interval length divided by $\pi$ minus two. Uniformly $|L|=O(k^{-1/2})$ there.

For any fixed field, the derivative cannot vanish on an open interval. Near the floor the first entry of $M$ stays positive throughout the short arc, so the weighted integral is strictly positive. Analyticity then excludes an interval of zeros. The large-frequency estimate is nonuniform at both extrema, and neither tube size nor the quadratic error in $v$ is controlled uniformly in $n$. A cancellation at fixed regular height only gives $\mathcal A(v,y)=\mathcal A(0,y)+O(|v|^2)$ for that field.

## A low-frequency example

Choose $\beta=2$, $n=3$, $a=5/2$. Then $\omega=\sqrt{11}/2$ and $M_{11}(\pi)=-\cos(\pi\omega)<0$. The first derivative is positive near the floor and tends to negative infinity near the top. Indeed on a fixed left neighbourhood of $\pi$ its numerator is bounded above by a negative constant, while $d\le(\pi-\phi)^2/2$ makes the negative contribution diverge logarithmically. The remaining integral stays bounded. Thus this particular nonresonant example has an interior zero even without numerical quadrature.

For a narrower bracket, run [check_circular_action.py](../../scripts/check_circular_action.py). It estimates $L_1/\sqrt y$ by substituting $\phi=\theta(1-u^2)$ on the half interval. Then $d=u^2D$, with $D=\theta\sin(\theta-t)\operatorname{sinc}(t)$ and $t=\theta u^2/2$. The remaining factor is $2\theta G(d/y) M_{11}(\phi)/\sqrt D$. A sum of interval ranges on 2048 equal panels using outward integer arithmetic (unit $10^{-25}$) gives enclosures rounded out to $[1.056,1.081]$ at $\theta=1.5$ and $[-0.927,-0.599]$ at $\theta=2.5$. Cosine uses the polynomial through degree 61 and the absolute degree-62 Taylor remainder. Integrating that polynomial for $\cos(tx)$ over $0\le t\le1$ gives the sinc bound. The script is an independent arithmetic check, outside the Lean trust boundary. No uniqueness of the zero is assumed.

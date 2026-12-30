# A phase bound during approximation

## 1. Couple the box to all the collision rows

Fix numerical units as in boundary90 §§2–4. Let $u=p/(m_i c)$, $a=(1+|u|^2)^{1/2}$ and $F_i$ be per $du$ so $f_i=NF_i/(m_i c)^3$ per $dp$ with fixed density unit $N$. Take
$$
 \delta=\epsilon^{60},\qquad \delta_i=\frac{N\delta}{(m_i c)^3},\qquad
 R_i(z)=z(1-\delta_i z).
$$
These are numerical quantities in fixed units. Here $R_i$ denotes mobility. The stationary populations are separate. Use $0\le F_i\le 1/\delta_i$ on each **mobile charged** species. Take small enough $\epsilon$ that all initial data lie in this box. There is no upper cap on neutrons or stationary marks. No cap is imposed on the final physical equations.

For $F=F_i(x,u)$, $G=F_j(y,w)$ and $A=A_\epsilon$ of boundary94 (3), take the ordered elastic row
$$
 \kappa_{ij}\operatorname{div}_u
 \int A\big[R_j(G)\nabla_u F-\eta_{ij} R_i(F)\nabla_w G\big]
   q(x)q(y)\zeta_\ell(x-y)\,dy\,dw .
$$
Here $\eta_{ij}=m_i/m_j$. Use the even compact spatial probability kernel at $\ell=\epsilon^8$ and the factor $q=(1+\epsilon\overline m)^{-1}$ from the transport supplement of cycle 116. The bar uses that kernel on the summed mobile charged count $m$. Add $\nu\Delta_u F_i$ once per mobile charged equation, $\nu=\epsilon$. At fixed positive $\epsilon$ the resulting system continues strongly throughout the finite clock. The constants below can diverge as $\epsilon$ tends to zero.

## 2. Preserve the same increments on all legs

Keep the initial constraint correction of boundary93 §4, now using the even smooth probability kernel of radius $\epsilon^{100}$ on both gas sources and fields felt by the gas. Use the stationary comparison turns, smooth prescribed processing, bounded momentum-independent gravity and smooth Ohmic response of layer115. For the nuclear graphs keep the weights of construction116 §§2–4 including the four-leg product on both directions of the reciprocal graph. Multiply each elementary event by
$$
           \prod_{\text{charged outputs }k}(1-\delta_k F_k)
$$
evaluated on the corresponding legs. This weights every increment, including the incident sinks. For material scattering and release into a mobile charged state multiply the transfer by that state's vacancy, at the actual receiving momentum. Use the same value when subtracting the transfer from its parent. Capture into a stock has no vacancy multiplier.

For the convolved elastic rows take opposite partners together in both spatial variables. They preserve global momentum and kinetic energy by symmetry and the null direction of $A$. The added Laplacian preserves local count and momentum. If $\mu_i$ denotes the numerical particle rest energy of boundary93 §5, its global contribution to the energy derivative is bounded between zero and
$$
 3\nu\sum_i\mu_i\int F_i\,dx\,du
$$
because $\Delta_u a=2/a+1/a^3$. The same estimate applies against bounded spatial weights with their supremum. The auxiliary diffusion dissipates the convex entropy with derivative $\log(F_i/(1-\delta_iF_i))$ plus a species constant. Thus this device introduces no surviving kinetic drive. Its dissipation can enter a nonnegative defect. The power ledger of an actual machine needs a separate proof.

## 3. Make the partner coefficients bounded before differentiating

Integrate in $w$ in §1. Summing over partners gives
$$
 \operatorname{div}_u\big(D_i\nabla_u F_i+C_i R_i(F_i)\big),\qquad
 D_i=\nu I+\sum_j\kappa_{ij}\int A R_j(G)\,d\pi,\qquad
 C_i=\sum_j\kappa_{ij}\eta_{ij}\int K G\,d\pi ,
$$
where $d\pi=q(x)q(y)\zeta_\ell(x-y)\,dy\,dw$ and $K=\operatorname{div}_w A$. This includes the added diffusion. The drift uses the full partner density.

For local iteration only, project the previous charged density onto $[0,1/\delta_j]$ inside the three partner calculations $D_i,C_i,q$. Thus $D_i\succeq\nu I$. Each spatial derivative may act on the kernels, including in $q$. The first momentum variable only differentiates the smooth regularized matrices. Their ordinary and boost derivatives are bounded at fixed scale by boundary94 §§3–4, including the large-momentum part. Hence all required coefficient derivatives are bounded by a constant depending on the scale and total count on the box, or on a bounded weighted square norm during iteration. In the latter case use Cauchy in position and momentum against the compact spatial kernel and weight $a^{-20}$ in momentum.

These coefficients are locally Lipschitz from the order-zero weighted norm to the unweighted supremum by the same estimate. Neither step differentiates a box projection. The global norm estimates will use $0\le R_j(G)\le G$ on the actual positive-scale solution.

## 4. The derivative at which continuation might fail

Use all words $P$ of length at most eight in spatial derivatives and boosts $a\partial_{u_j}$, with weight $W=a^{20}$. Denote the summed square-integral norm by $X_8$, also including stocks and the fields in spatial $H^8$. Let $U_P=WP F_i$. Commute first with a momentum divergence. The resulting expression is
$$
 WP\operatorname{div}_u V=\operatorname{div}_u(WP V)
         +\sum_{|P'|<|P|}\operatorname{div}_u(b_{P'}WP' V)
         +\sum_{|P'|\le |P|}d_{P'}WP' V
$$
with bounded coefficients. Indeed the boost commutator with an ordinary momentum derivative is $-(u_j/a)\partial_{u_k}$ for the boost of index $k$ and derivative of index $j$. All derivatives of the resulting ratios needed here are bounded.

Take $V=D_i\nabla_u F_i+C_i R_i(F_i)$. The only top derivative of the diffusive flux is $D_i\nabla_u U_P$. Every other term of that flux **inside** a divergence has square norm bounded by $C_\epsilon X_8$ since a momentum derivative on a shorter word has order at most eight. The last sum outside the divergence can additionally cost $C_\epsilon\sum_P\|\nabla_u U_P\|_2$. The same commutation for the drift requires just $\|R_i(F_i)\|_{X_8}$ for the gas component. The next section bounds this linearly.

Pairing with the $U_P$ and integrating once in momentum now gives the upper
$$
 -\tfrac{\nu}{2}\sum_P\|\nabla_u U_P\|_2^2+C_\epsilon X_8^2 .
$$
This avoids losing one derivative in the quadratic drift. No estimate uniform in $\nu$ of this high norm is used.

## 5. Product estimates with a phase cap

For weights through $a^{20}$, products of bounded populations obey the ordinary tame estimate, linear in their total high norm with a constant depending on their suprema. On $a\asymp A_0$ rescale to $u/A_0$ as in wall90 §4 and insert a cutoff on a larger annulus. The boost norms are uniformly equivalent there to ordinary derivatives. Apply the product rule and interpolate a derivative of order $j$ in a product of total order $m>0$ into $L^{2m/j}$ between the supremum and the order-$m$ norm. Undifferentiated factors cost their suprema. After multiplication by the common factor $A_0^{20+3/2}$ on returning to physical momentum volume in these coordinates, sum the squared estimates by finite overlap. This gives the required drift estimate. It also covers the vacancy in the material operators. The changes $u\mapsto s O u$ and their inverses cost fixed constants since all contraction factors have a fixed positive lower bound.

At fixed scale all four legs of every active nuclear graph lie on a compact momentum set by the incident cutoffs and energy conservation. The boost proof of construction116 §4 applies with the extra smooth vacancy factors. Differentiation moves the full event and does not hit invariant fit switches. Apply Hölder on the graph using the bounded one-leg marginals, including the output test in square norm. This gives a linear high estimate on bounded ranges of the populations, with allowance for an additive constant on the common spatial support. The order-zero difference bound follows by a telescoping product and Cauchy with the same marginals. There is no use of a velocity derivative of a measured angular law.

## 6. The signed iteration can be closed before proving positivity

Start from the fixed initial data of construction116 or thermal116. Freeze on the preceding iterate the partner calculations of §3, the Lorentz coefficients, the drift flux $C_i R_i(F_i)$ as an inhomogeneous flux, and the nuclear and material terms. In those last terms use the preceding densities without projection, extending the reaction saturations smoothly to negative values with their positive formula on $[0,\infty)$. On their fixed-scale compact support this is possible with bounded derivatives on bounded sets. Use no projection on the first-leg drift. Solve Maxwell with the preceding gas current and its linear Ohmic term. Gauss is required on the converged system.

The linear solve uses existence84 §5 with the weighted justification of lifting84 §9. One can first smooth the resulting coefficients and fluxes, preserving the lower diffusion bound. For spatial parabolic regularization add a further vanishing viscosity on the original unknown as there. All differentiated flux estimates are uniform as this *further* viscosity vanishes, using the retained $\nu$ in momentum. For the linear solve, the ordinary spatial Laplacian commutes with the weight and boosts. The field, prescribed acceleration and streaming estimates of existence84 §4 and lifting84 §5 apply.

In §4 the drift contribution in this iteration costs $C_\epsilon$ times the preceding squared norm on a fixed high-norm ball after absorption. The other source terms of §5 are bounded on such balls. Integrating gives a common local interval by choosing the length small enough. The spatial support estimate for the iterates also holds on that interval. Sources vanish outside the preceding spatial support and the only spatial derivative in the kinetic equation transports at speed at most one in these units. One can use the localized square estimate outside the expanding initial ball after removing the further spatial viscosity.

## 7. Convergence and the invariant box

In the zeroth weighted difference estimate the changed diffusion coefficient multiplies one gradient of the known gas inside a divergence. Apply §3, pair by parts, and use the high bound to control this known gradient. Absorb the derivative on the new difference by $\nu$. Treat the changed known drift flux by the same absorption. Changes of force and of lower-order terms cost the preceding difference on the same ball as in §§3–6. For consecutive differences $d_n$ in zeroth norm this gives
$$
 d_{n+1}^2(t)\le C_\epsilon\int_0^t(d_{n+1}^2+d_n^2)\,ds .
$$
Gronwall and the factorial iteration give strong convergence in the zeroth norm, then through order seven by interpolation and boundedness in order eight.

Let $\mathcal P$ project each mobile charged density onto its box and every other population onto $[0,\infty)$. Test the equations of the local solution by $f-\mathcal P f$ for each population, in unweighted square integrals. Streaming and Lorentz force preserve this test. Diffusion dissipates at least $\nu\|\nabla_u(f-\mathcal P f)\|_2^2$ on mobile charges. There the mobile elastic drift flux off the box is bounded by $C_\epsilon|f-\mathcal P f|$ since the mobility vanishes at both endpoints. Absorb by the diffusion.

Evaluate the nuclear and material sources first at the projected vector. At a zero component there is no loss. At a charged mobile ceiling there is no gain. Their pairing is thus nonpositive. The cost of replacing the projected vector by the solution is bounded by $C_\epsilon$ times squared distance by the order-zero Lipschitz argument on bounded values. This proves zero distance by Gronwall. All projections in the coefficient construction can now be removed.

## 8. Continue at each positive scale

Charge, total particle number and finite speed of the gas hold as in boundary93 §§4–5. The global energy estimate there, with the Ohmic modification, changes by at most the time integral in §2. Hence both total count and field energy stay bounded. Spatial smoothing of the fields bounds their required derivatives at each positive scale. The comparison winding and conductor coefficients are smooth with the specified bounds.

For a stationary charged stock, capture from a bounded mobile population with bounded rate gives a finite value upper over the entire interval. The neutron gains are bounded at fixed scale by the compact graph marginals and the bounded charged inputs. Neutron mobile and stored populations have linear transfer rules with bounded rates and Jacobians. Their suprema obey a linear Gronwall bound. The same holds for each boundedly driven initial neutral stock in the specified model. These estimates use the full reaction output, including all fast particles.

Thus the constants in §§3–5 are bounded throughout the clock. Together with Maxwell skew evolution and the bounded linear Ohmic term they give
$$
 \frac d{dt}X_8^2\le C_{\epsilon,T}(1+X_8^2).
$$
Time derivatives are bounded through order six. The interpolation and restart argument of existence84 §7 continues the solution over the whole finite interval without altering any state or data. In particular $S$ or any other observable must be followed from its actual initial value. The iteration and invariant box are just tools to pass to small scales. The estimates at this stage give no strong regularity of the limit, duration of performance, certified physical loss sign or verified discharge.

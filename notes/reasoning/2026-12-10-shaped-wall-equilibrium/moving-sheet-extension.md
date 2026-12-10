# A positive pressure jump with exactly zero net toroidal plasma current

Fix one sufficiently small N-220 geometry and one of its two certified-frequency target tori \(\Sigma\). Write \(H\) for the filled harmonic field in its original normalization. There is a set of positive pressure jumps of positive one-dimensional measure in every sufficiently small interval \((0,p_*)\) for which the following construction works. Keep \(H\) inside \(\Sigma\), put a uniform pressure \(p>0\) there, and attach a harmonic vacuum field outside. Both fields are tangent to \(\Sigma\), total pressure is continuous, and the net toroidal current through a meridional cut is exactly zero. The outer field has analytic magnetic tori enclosing \(\Sigma\) arbitrarily closely. Any such torus can be the new magnetic boundary. Choosing the original outer target \(T_2\) as the pressure sheet preserves the original two inner-side windings and the interior magnetic well.

The original N-220 wall cannot be this exterior magnetic boundary if the intervening region is current-free throughout. The argument below proves both assertions for the same seed. The results are mathematical deductions from the analytic N-220 construction and published KAM theorems. The pressure set, collar width, stability, and engineering margins have no quantitative certification here. [N-220 construction and specified windings](../2026-12-09-shaped-wall/05_final_manuscript.md) · [Prior pressure-sheet and twist analysis](stability.md)

## The pressure-jump equation and the periods

Write \(g\) for the induced Euclidean surface metric, \(\alpha=H^\flat|_\Sigma\), and \(\alpha_+\) for the exterior trace. Both one-forms must be closed for a vacuum continuation. Since their vectors are tangent, the static stress jump with exterior pressure zero is exactly

\[
 |\alpha_+|_{g^{-1}}^2-|\alpha|_{g^{-1}}^2=2\mu_0 p.
\]

Integration around a meridian gives \(\int_m\alpha=0\), since \(H\) fills its solid torus without current. The exterior period \(\int_m\alpha_+/\mu_0\) equals the enclosed net toroidal current by Ampère's law. Equating the *two* periods of both one-forms would give \(\alpha_+-\alpha=du\) with \(u\) single-valued, so at any extremum of \(u\) the two field strengths coincide. A positive jump therefore requires a period change. Changing just the longitudinal period is compatible with zero net toroidal current. The surface current density itself is \(\hat n\times(B_+-H)/\mu_0\), which is nonzero at every point for \(p>0\). [McGann, Hudson, Dewar and von Nessi, pressure-jump Hamiltonian](https://arxiv.org/abs/1002.3499) · [MacKay, invariant tori and finite-jump obstructions](https://doi.org/10.1063/5.0258987)

## The invariant graph with prescribed meridional period

Choose \(2\pi\)-periodic analytic linearizing angles \(\phi\) on \(\Sigma\) for the physical \(H\)-flow. The ratio of the angular frequencies \(\omega_1/\omega_2\) is one of the two N-220 quadratic irrationals \(\sqrt2/8,\sqrt2/2\) in the physical frame. One obtains these angles from the analytic invariant-circle conjugacy of the actual return map by solving the cohomological equation for its positive analytic return time. This corrects the varying flight time; the return rotation alone is not a continuous-time conjugacy. The analytic bootstrap and nonzero physical return shear are detailed in the earlier analysis. [Analytic bootstrap, González-Enríquez and de la Llave, Theorem 7](https://www.maia.ub.es/dsg/2007/0704gonzalez.pdf#page=29) · [Project check of the roof and shear](stability.md)

Let \(G(\phi)\) be the induced metric matrix and \(a\) the period vector of \(\alpha\), divided by \(2\pi\). In these angles \(G\omega=a+\partial u\) for a periodic \(u\), hence
\(\omega\cdot a=\langle|H|^2\rangle_\phi>0\). On \(T^*\Sigma\) translate the zero section by the closed form \(\alpha\). The pressure-jump Hamiltonian in the translated momentum \(I\) is exactly

\[
 K(\phi,I)=\tfrac12\bigl(|\alpha+I|_{g^{-1}}^2-|\alpha|_{g^{-1}}^2\bigr)
       =\omega\cdot I+\tfrac12 I^T G^{-1}(\phi)I .
\]

The zero section is an analytic invariant Lagrangian torus of frequency \(\omega\). Its averaged quadratic Birkhoff coefficient is \(\langle G^{-1}\rangle_\phi>0\). More importantly, exact symplectic normal forms preserve the two periods of the Liouville form. After finite-order Birkhoff normalization at this Diophantine torus, the counterterm theorem of Eliasson, Fayad and Krikorian supplies a smooth frequency map \(c\mapsto\Omega(c)\), with \(\Omega(0)=\omega\). Where \(\Omega(c)\) satisfies the chosen uniform Diophantine bound, an exact symplectic transformation takes the constant section \(I=c\) to an analytic invariant torus of \(K\). For small \(c\) its projection to the base is a diffeomorphism. The torus is the graph of a closed form \(\eta_c\) with period vector exactly \(c\) in the divided-by-\(2\pi\) convention. This tracks the action even through the preliminary finite normalizations, which are exact symplectic and isotopic to the identity. The projected flow is \((\alpha+\eta_c)^\sharp\). [Eliasson, Fayad and Krikorian, §3 and Corollaries 4.3–4.4](https://arxiv.org/pdf/1311.7334#page=18)

Take \(c=t a\), \(t>0\). The desired total cohomology is now \((1+t)[\alpha]\); its meridional period is zero and its longitudinal period changes by the fraction \(t\). The following one-dimensional selection matters, because positive measure in the full two-dimensional action domain alone would say nothing about this prescribed line. The smooth ratio \(r(t)=\Omega_1(ta)/\Omega_2(ta)\) starts at the bounded-type \(r(0)\). Choose \(\tau>2\) and a small fixed \(\gamma>0\). Slopes obeying \(|r-p/q|\ge\gamma q^{-\tau-1}\) have one-sided density one at \(r(0)\). Indeed \(|r(0)-p/q|\ge bq^{-2}\) for some \(b>0\). For \(\gamma<b/2\), forbidden intervals meeting the distance-\(h\) neighborhood of \(r(0)\) require \(q\gtrsim h^{-1/2}\). There are \(O(hq+1)\) possible numerators for each such \(q\), so the excluded length is \(O(\gamma(h^{(\tau+1)/2}+h^{\tau/2}))=o(h)\). Reduce the vector Diophantine constant to account for the lower bound on \(|\Omega_2|\).

If \(r\) is constant on \([0,t_*]\), every small positive \(t\) in this interval passes the frequency test. Otherwise its image contains a one-sided interval starting at \(r(0)\). The good slopes occupy positive measure there, and their preimage has positive measure because \(r\) is Lipschitz. Apply this independently to every sufficiently short positive segment. This argument also covers vanishing directional derivatives of the rotation number. [Eliasson, Fayad and Krikorian, the action-segment argument in §7.1](https://arxiv.org/pdf/1311.7334#page=23)

On a good graph the Hamiltonian is a constant \(E(t)\), and \(\alpha_+=\alpha+\eta_{ta}\) solves the required equation with \(p=E(t)/\mu_0\). The normal-form changes of coordinates give a smooth family of candidate graphs across all nearby \(t\), analytic in their angles, whether or not the graph is invariant. For these graphs \(\langle\eta_{ta}\rangle=ta\) and \(\eta_{ta}=O(t)\). Averaging \(K\) on them therefore extends \(E\) smoothly and gives

\[
 E(t)=t\,\omega\cdot a+
        \tfrac12\langle\eta_{ta}^{T}G^{-1}\eta_{ta}\rangle .
\]

Its derivative at zero is strictly positive. Thus positive measure in \(t\) gives positive measure in pressure in every sufficiently small right neighborhood of zero. There is also a finite consistency test on every actual solution in this class. At a critical point of a periodic primitive of \(\alpha_+-(1+t)\alpha\), the two forms satisfy \(\alpha_+=(1+t)\alpha\). Hence

\[
 (2t+t^2)\min_\Sigma |H|^2
 \ \le\ 2\mu_0p\ \le\
 (2t+t^2)\max_\Sigma |H|^2 .
\]

## A computable pressure law at fixed longitudinal period

On the chosen cover write \(a=a_i\,d\phi_i\), \(A(\phi)=a^TG^{-1}a\), \(s=\omega\cdot a\), and put \(J=2\mu_0p\). The constant-coefficient form \(a\) is closed, and \(\beta_1=\alpha+ta\) has exactly the desired periods. Its squared-strength jump is \(2ts+t^2A(\phi)\) because \(G^{-1}\alpha=\omega\). For any exact solution at those periods the difference from \(\beta_1\) is a periodic exact form. At a maximum of its primitive the trial and exact covectors agree. In particular,

\[
  2ts+t^2\min_\Sigma A\ \le J \le\ 2ts+t^2\max_\Sigma A .
\]

The same argument applied to two exact solutions proves **uniqueness of the pressure jump at given periods**, even when uniqueness of the traces is unknown. Since \(a\ne0\) and the metric is positive definite, \(A\) has strictly positive minimum. For positive \(t\) this gives a strictly positive quadratic correction to the linear pressure prediction.

The normalization of the second-order coefficient uses the flat invariant \(\phi\)-average of \(A\), rather than a Euclidean surface-area average. Let \(M=\langle A\rangle_\phi\). Solve \(2\omega\cdot\partial\chi=M-A\) by its mean-zero Fourier series. The analytic numerator decays exponentially, and the Diophantine denominators grow at most polynomially after inversion, so \(\chi\) is real analytic on a narrower strip. With \(P=\langle a,d\chi\rangle_{g^{-1}}\) and \(Q=|d\chi|_{g^{-1}}^2\), the explicit corrected trial \(\beta_2=\alpha+ta+t^2d\chi\) has squared-strength jump

\[
  2ts+t^2M+2t^3 P(\phi)+t^4 Q(\phi).
\]

Thus on every accepted action, with constants evaluated solely on the unperturbed torus,

\[
  \big|2\mu_0p-2ts-t^2\langle a^TG^{-1}a\rangle_\phi\big|
      \le |t|^3\left(2\max_\Sigma |P|+|t|\max_\Sigma Q\right).
\]

These comparisons require no derivative of the KAM family with respect to \(t\). In the uniform axial cylinder \(A\) is constant, one can take \(\chi=0\), and the quadratic expression is exact. For N-220 the coefficients are specified by its actual linearizing angles and metric. Their numerical values would require independent control of those data. The Lean module proves the existence of the actual critical point from double periodicity and a compact square, the comparison, uniqueness, both Hilbert-space expansions and the quantitative error estimate. Existence of the exact torus, the physical coordinate identification, and the Fourier construction of \(\chi\) remain mathematical inputs to those formal theorems. [SheetAction.lean](../../../PlasmaLean/Theory/Equilibrium/SheetAction.lean)

## Vacuum continuation, the two twists and the enclosing wall

On analytic patches use a primitive of \(\alpha_+\) for the Dirichlet datum of a harmonic potential and zero for its normal derivative. The analytic Cauchy theorem gives a unique local continuation. The patchwise potentials differ by constants and their gradients glue. Compactness gives a vacuum collar. The angle-analytic KAM graphs are controlled on a common narrower strip at each fixed seed as \(t\to0\); alternatively, the first normal derivatives of the new field on \(\Sigma\) are determined directly by its trace, the surface geometry, curl zero and divergence zero. Thus the physical twist on \(\Sigma\) depends continuously on the trace and its linearizing embedding. The nonzero N-220 twist persists for small accepted \(t\). The projected graph flow gives exactly the required Diophantine physical vector field on \(\Sigma\). The divergence-free KAM accumulation theorem then gives embedded analytic invariant tori of the exterior field on the outer side, as close to \(\Sigma\) as desired. Its flux obstruction vanishes: the field is tangent to \(\Sigma\), so its flux through every parallel torus is zero. [Enciso, Luque and Peralta-Salas, Definition 6.1 and Corollary 6.3](https://arxiv.org/pdf/2104.08149#page=25)

The cited authors' type-I matrix and their ambient type-II twist address different operations. With their normalization \(\omega\cdot a=1\), take \(R=-u+\mathrm{constant}\) in Definition 3.1. Writing \(A=\langle G^{-1}\rangle\), their matrix is \(M=A+(\omega-Aa)\omega^T\), with \(\det M=\det A\,\omega^TA^{-1}\omega>0\). For the harmonic seed the type-II test reduces to nonzero ambient twist, verified from N-220's return shear. Their Theorem 5.1 allows both periods to vary and yields \(|X|^2=(1+b)|H|^2+c\) in normalized variables. Dividing \(X\) by \(\sqrt{1+b}\) keeps the interior field fixed. The normalized jump \(c/(1+b)\) is continuous with derivative one at zero since \(b=O(|c|)\), so every sufficiently small positive gap is attained **with free periods**. Our action-ray argument imposes an additional period condition and supplies a positive-measure subset. Their §4 uses a nonzero interior Beltrami eigenvalue in its presentation. The intrinsic equation and the harmonic Cauchy argument above apply directly at eigenvalue zero. For a nonzero exterior Beltrami eigenvalue the closed trace also admits the local curl-Cauchy extension, but that layer has a bulk current, so Ampère's law for the full shell must include it. [Enciso, Luque and Peralta-Salas, Definitions 3.1/4.1, Theorem 5.1 and Appendix B](https://arxiv.org/pdf/2104.08149)

Finally, suppose both \(\Sigma\) and the original N-220 wall \(W\) must be magnetic boundaries of one current-free shell. The original field \(H\) is already tangent to both. A harmonic field on this shell with zero meridional period is a constant multiple \(kH\): choose \(k\) to match its longitudinal period, then the field difference is an exact harmonic gradient with homogeneous Neumann conditions on both boundaries, hence vanishes by integration by parts. The sheet equation reduces to \((k^2-1)|H|^2=2\mu_0p\). The nonconstant strength of \(H\) on either N-220 target rules this out for \(p>0\). This proof also applies to any other original invariant enclosing wall when both surfaces and the inner field are retained. A round periodic cylinder with a uniform axial field checks the necessary hypothesis: there the same wall works with an exterior axial field \((1+t)H\).

A new exterior magnetic torus can be held mechanically or can carry a supported source sheet with zero field beyond it, inside the original vessel. The second arrangement changes the current sources and the wall traction. A prescribed finite set of coils, interface stability, and a smooth radial pressure pedestal would require additional results. Allowing the pressure interface to leave the original field's invariant surfaces and solving both fields afresh is also a different fixed-wall boundary-value problem. [Prior same-wall obstruction and enclosure with an external sheet](stability.md) · [Enciso, Luque and Peralta-Salas, free-boundary construction and Remarks 1.4–1.5](https://ems.press/journals/jems/articles/13816001)

## Dimensional pressure when the drive period is adjustable

One accepted jump \(p>0\) suffices for any prescribed positive **dimensional** pressure \(p_*\) on the same geometry if the inner drive period is free. Multiply both magnetic fields and their periods by \(c=\sqrt{p_*/p}>0\). The normal magnetic stresses and plasma pressure all scale by \(c^2\), the discontinuous traces remain tangent on their respective sides, and Ampère's law scales every fixed loop current by \(c\), hence retains exact zero. The embedded C1 certificate on the retained inner-side field uses exactly its original surfaces, angular parametrizations and windings. At a material jump it uses a smooth one-sided continuation wherever ambient continuity on a poloidal loop is required. With a positive reference field \(B_{\mathrm{ref}}\), \(\beta=2\mu_0p/B_{\mathrm{ref}}^2\) is invariant. A specified beta must already hold at the selected action. Holding an original \(5\,\mathrm T\) reference at \(5\,\mathrm T\) forces \(c=1\) and leaves its seed pressure as the only possibility under this operation. The actual field amplitude, driving current and dimensional engineering loads must be checked at the scaled operating point. [ShapedWallSheet.lean](../../../PlasmaLean/Design/ShapedWallSheet.lean)

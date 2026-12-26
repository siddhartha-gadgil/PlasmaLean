# A geometric lower bound on field-strength variation at a magnetic wall

Let \(D\subset\mathbb R^3\) be any bounded smooth domain filled by a smooth nonzero vacuum field with \(B\cdot n=0\) on its boundary. Write \(V=|D|\), \(M=\max_{\partial D}|B|\) and \(m=\min_{\partial D}|B|\). For every origin \(o\), put \(w=(x-o)\cdot n\), \(w_+=\max(0,w)\). Then

\[
 1-\frac{m^2}{M^2}\ \ge\
 \frac{2V}{\int_{\partial D} w_+\,dA}.
\]

In particular a tangent vacuum field of constant magnitude on a closed outer wall is impossible at every aspect ratio. The same estimate applies to any individual closed invariant magnetic surface bounding an interior on which the vacuum field is regular.

To derive it, use the Maxwell stress \(T=B\otimes B-|B|^2 I/2\). Vacuum gives \(\operatorname{div}T=0\); the trace is \(-|B|^2/2\) and \(Tn=-|B|^2 n/2\) on the boundary. Applying the divergence theorem to \(T(x-o)\) gives \(\int_D|B|^2=\int_{\partial D}w |B|^2\). On the other hand \(\Delta |B|^2=2|DB|^2\ge0\) so the left side is at most \(VM^2\). Since \(\int_{\partial D}w=3V\),

\[
 2VM^2\le\int_{\partial D}w(M^2-|B|^2)
 \le (M^2-m^2)\int_{\partial D} w_+ .
\]

Translations can be chosen to strengthen the right side in the first display. For a circular torus of major radius \(R\) and minor radius \(a\) about its geometric centre, \(w=a+R\cos\theta\) and \(dA=a(R+a\cos\theta)\,d\theta\,d\phi\). At large aspect ratio the lower bound is \(\pi a/R+O((a/R)^2)\), while the unique azimuthal vacuum field gives \(1-m^2/M^2=4a/R+O((a/R)^2)\). Thus the estimate detects the correct scale in this example. It constrains the amplitude of mirror variation; it gives no particle loss estimate by itself. [Magnetic virial and Maxwell stress](https://doi.org/10.1017/S0022377816000489)

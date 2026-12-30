/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditWindingRadius

/-! # Uniform pressure labels, inverse labels and curvature for the whole window -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric
open scoped Interval

namespace WindingAudit

variable {g : MetricData} {κ γ : ℝ} {a : Surface g κ} {q : Plan} {u : Setup q}
  {s L E x d m M r : ℝ} {t : ℝ} {J : Lift} {A : Angular}
variable {δ D B ρ β : ℝ}

structure Family (a : Surface g κ) (γ ρ s C r m M L D : ℝ)
    (J : ℝ → Lift) (A : ℝ → ℂ → Angular) : Prop where
  disk : 0 < ρ
  width : 0 < s
  bound : 0 < C
  radius : 0 < r
  low : 0 < m
  high : 0 < M
  scale : 0 < D
  branch : ∀ x ∈ patch κ (2*γ) ρ, Branch a x (ρ/2) s r C (J x) (A x)
  domain : ∀ t : ℝ, |t| < ρ/2 → ∃ U : Domain (g.H t) (g.V t) m M, U.S = g.safe t r
  deviation : ∀ x ∈ patch κ (2*γ) ρ, ∀ t : ℝ, |t| < ρ/2 →
    |x| ≤ |κ|+1 ∧ D*error κ x t/2 < (a.s/2)/8 ∧
    (0 < error κ x t → ∀ G, Realized g t x r (J x t) (A x t) G →
      Adjusted a t x r (J x t).b.re s L D G)

theorem family (a : Surface g κ) (pg : 0 < γ) (lg : γ ≤ 1)
    (hκ : κ ∈ retained (2*γ) 1) :
    ∃ ρ s C r m M L D J A, Family a γ ρ s C r m M L D J A := by
  obtain ⟨q,u,d,m,M,r,p⟩ := models a pg lg hκ
  obtain ⟨δ,h⟩ := Setup.linear_window q p.pos
  obtain ⟨b,B,ρ,pb,cb,tiny,pB,be,bt,pρ,one,time,disc,slope,cap⟩ := radius p h
  have c (z) (hz : z ∈ strip (q.s/2)) : ContinuousAt a.l.W z :=
    (a.smooth.w z (smaller ((half_le_self (by linarith [positive q])).trans p.width) hz)).continuousAt
  obtain ⟨C,pC,v⟩ := values (positive q) a.id c q.L (|κ|+1) (mul_pos pb (half_pos q.hr)).le
  have ex (x) (hx : x ∈ patch κ (2*γ) ρ) := by
    obtain ⟨j,y,k⟩ := patch_reduce hx one
    exact build p h pb cb tiny pρ time disc j (y.trans slope) (v _ k)
  let _ : Nonempty Lift := ⟨u.seed⟩
  choose! J A br using ex
  refine ⟨ρ,q.s/2,price ρ (q.s/2/2) C,r,m,M,q.L,B*(q.r/2),J,A,
    pρ,positive q,pC.trans_le (le_max_left _ _),p.radius,p.low,p.high,
    mul_pos pB (half_pos q.hr),br,?_,?_⟩
  · intro t ht
    obtain ⟨U,e,_⟩ := p.domain t ((ht.trans_le (half_le_self pρ.le)).trans_le time)
    exact ⟨U,e⟩
  intro x hx t ht
  obtain ⟨j,y,k⟩ := patch_reduce hx one
  have b' := cap _ _ y ht
  have n : B*(q.r/2)*error κ x t/2 < q.s/2/8 := by
    rw [mul_right_comm B]
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right b' (half_pos q.hr).le) (by norm_num)).trans_lt tiny
  exact ⟨k,n.trans_le (by gcongr; exact p.width),fun e G m =>
    adjust p h j ((ht.trans_le (half_le_self pρ.le)).trans_le time)
      pB be bt e (b'.trans cb) n G m.safe⟩

end WindingAudit
end PlasmaLean.Circular.CoilControl.Newton

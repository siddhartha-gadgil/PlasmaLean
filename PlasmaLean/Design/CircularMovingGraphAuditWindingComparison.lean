/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditWindingBranch
public import PlasmaLean.Design.CircularMovingGraphAuditSlopeFull
public import PlasmaLean.Design.CircularScaledCollar

/-! # Rescaling the lift preserves the full differential -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric
open scoped Interval

namespace WindingAudit

variable {g : MetricData} {κ γ : ℝ} {a : Surface g κ} {q : Plan} {u : Setup q}
  {s L E x d m M r : ℝ} {t : ℝ} {J : Lift} {A : Angular}
variable {δ D B ρ β : ℝ}

open PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.ReferenceAudit
def error (κ x t : ℝ) := |x-κ|+|t|

/-- A possibly renormalized potential with the very same differential.
The smaller run is used only for bounds, so arbitrary dependence of its
labels on the parameters causes no loss of holomorphy for the original lift. -/
def Adjusted {κ : ℝ} (a : Surface g κ) (t x r β s L D : ℝ)
    (G : TiltGraph (g.H t) (g.V t) (1/2) 2 x β) :=
  ∃ Y : TiltGraph (g.H t) (g.V t) (1/2) 2 x β,
    g.Winding t x r β Y ∧ AnalyticOnNhd ℝ Y.F univ ∧ AnalyticOnNhd ℝ Y.A univ ∧
    fderiv ℝ Y.F = fderiv ℝ G.F ∧ PotentialControl Y.F a.l.W (s/2) L (D*error κ x t) x

theorem adjust (p : Prepared a γ u d m M r) (h : Setup.LinearWindow q δ)
    (hx : x ∈ patch κ (2*γ) 1) (ht : |t| < d)
    (pb : 0 < B) (be : 1 ≤ B*q.e/2) (bt : 1 < B*δ)
    (pe : 0 < error κ x t) (cap : B*error κ x t ≤ 1)
    (tiny : B*(q.r/2)*error κ x t/2 < (q.s/2)/8)
    (G : TiltGraph (g.H t) (g.V t) (1/2) 2 x β)
    (i : ∀ z, (z,G.mom z) ∈ g.safe t r) :
    Adjusted a t x r β (q.s/2) q.L (B*(q.r/2)) G := by
  obtain ⟨w,c⟩ := p.fixed x hx
  obtain ⟨U,e,b⟩ := p.domain t ht
  have hg : ∀ z, (z,G.mom z) ∈ U.S := by rwa [e]
  have small : |x-u.a| ≤ B*error κ x t*q.e/2 := by
    rw [p.slope]
    have l : |x-κ| ≤ error κ x t := le_add_of_nonneg_right (abs_nonneg _)
    linarith only [l,mul_le_mul_of_nonneg_right be pe.le]
  have strict : |t| < B*error κ x t*δ := by
    have l : |t| ≤ error κ x t := le_add_of_nonneg_left (abs_nonneg _)
    linarith only [l,mul_lt_mul_of_pos_right bt pe]
  have lab : slice (u.seed t).X = Prod.fst := by
    rw [p.initial,a.id]
    funext z
    simp [slice]
  obtain ⟨Y,j,f,g,v⟩ := Setup.controlled_graph h (mul_pos pb pe) cap w c small strict b
    (fun t _ => by rw [p.initial,a.zero]) lab p.low p.high G hg
  have k : TiltGraph.Curvature G Y m M := by
    have seg z := U.segment z _ _ (hg z) (j z)
    exact ⟨fun z y l => U.diff z y (seg z y l),fun z y l => U.curv z y (seg z y l)⟩
  have eq := (equal_slope G Y (by norm_num) p.low p.high k rfl).2.2.2
  rw [e] at j
  rw [p.initial,a.id,mul_right_comm B] at v
  exact ⟨Y,MetricData.winding a.reg.pos p.radius Y j,f,g,eq,
    v.potential (positive q) tiny (by
      rw [mul_right_comm B]
      exact (mul_le_of_le_one_left (half_pos q.hr).le cap).trans
        ((half_le_self q.hr.le).trans q.cap))⟩

end WindingAudit
end PlasmaLean.Circular.CoilControl.Newton

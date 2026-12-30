/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditOuterConstants

/-! # Uniform moving pressure families from one controlled central metric -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton
open scoped Interval
namespace ReferenceAudit

open OuterAudit MetricData.RealBounds

/-- For each later retention constant the strip, the error constant and the
pressure threshold are fixed before the field, the marked tori and the
pressure drop. A larger auxiliary set is used only inside the proof. -/
theorem metric_families {η R B₀ : ℝ} (pe : 0 < η) (pR : 0 < R) (κ : ℝ) :
    ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧
    ∀ γ ∈ Ioc (0:ℝ) η, ∀ l N : ℝ, 0 < l → 1 ≤ N →
    ∃ s C₀ ε : ℝ, 0 < s ∧ 0 < C₀ ∧ 0 < ε ∧
    ∀ C ≥ C₀, ∀ {K : ℝ → Map3} {G : Space → Space} {α x y t β : ℝ} {J : ℝ → Label},
      0 < α → x ∈ retained η 3 → |x-κ| < 1/4 → |y-κ| < 1/4 →
      t ∈ Ioc (0:ℝ) 1 → √t < ε → |x-y| < √t →
      (∀ i ∈ threeWindow (auxiliary η γ) α x,
        ∃ h : MarkedSeed (K i) (G ∘ K i) i β, J i = h.F) →
      ControlledData (threeWindow (auxiliary η γ) α x) (fun i => induced (K i) (G ∘ K i)) J l N →
      (induced (K x) (G ∘ K x)).RealBounds (J x) R B₀ →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ α ∧ 2*δ + |x-y| ≤ √t ∧
      ∃ S : ℝ → MetricSheet t m M β,
        OuterAudit.Family K G S (threeWindow γ δ x) (threeWindow γ δ y) s C := by
  obtain ⟨ρ,B,pρ,pB,le,normalize⟩ := constants (B₀ := B₀) pR
  have pm : 0 < lower ρ B := by unfold lower; positivity
  refine ⟨lower ρ B,upper B (ρ/2),pm,le,?_⟩
  intro γ hg l N pl pn
  have pr := half_pos pρ
  obtain ⟨s,μ,ps,_,pμ,get⟩ := controlled_achieved pl pρ pB pr pn
  obtain ⟨s',C₀,ε,ps',pc,ep,finish⟩ := OuterAudit.sample κ pρ pB ⟨pr,le_rfl⟩
    pμ pn ps pe hg.1 hg.2
  refine ⟨s',C₀,ε,ps',pc,ep,?_⟩
  intro C cl K G α x y t β J pα mx hx hy ht tiny wide mark data base
  have ax : x ∈ retained (auxiliary η γ) 3 :=
    smaller ((auxiliary_bounds pe hg.1).2.1.trans hg.2) mx
  obtain ⟨_,r,p',_,rc,a⟩ := get ax pα one_pos le_rfl ⟨ht.1.le,ht.2⟩ mark data (normalize base)
  let δ := min α (min r ((√t - |x-y|)/2))
  have dp : 0 < δ := lt_min pα (lt_min p' (half_pos (sub_pos.mpr wide)))
  obtain ⟨da,dr,dw⟩ := (show δ ≤ α ∧ δ ≤ r ∧ δ ≤ (√t - |x-y|)/2 by
    simp only [← le_min_iff]; exact le_rfl)
  have sz : 2*δ + |x-y| ≤ √t := by linarith
  refine ⟨δ,dp,da,sz,finish C cl hx hy mx ht tiny dp (dr.trans rc) sz ?_⟩
  exact OuterAudit.restrict a (fun _ h => ⟨h.1,le_trans h.2 dr⟩)

end ReferenceAudit
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

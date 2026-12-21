/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPathRadius

/-! # Inner and outer tube bounds for the component containing the axis -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.PhaseData
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

open Contract Forms Fields
variable {p : Poly}


variable {R z : ℝ → ℝ → ℝ} {ι a ε : ℝ}

def core (R z : ℝ → ℝ → ℝ) :=
  pathComponentIn (range (torusMap R z))ᶜ (circle 0)

theorem core_inner (lo : ∀ q, a ≤ torusRadius R z q) :
    {x | Metric.infDist x mirrorAxis < a} ⊆ core R z := by
  intro x hx
  apply (tube_joined hx).mono
  rintro y hy ⟨q,rfl⟩
  exact (lo q).not_gt hy

/-- Stop at the first contact with the outer tube, so the cylindrical
angle always exists on the part of the path used in the winding proof. -/
theorem core_outer (h : IrrationalTorus p R z ι) (ep : 0 < ε) (small : ε < 1)
    (hi : ∀ q, torusRadius R z q < ε) :
    core R z ⊆ {x | Metric.infDist x mirrorAxis < ε} := by
  rintro x ⟨γ,hγ⟩
  by_contra bad
  have out : ε ≤ Metric.infDist x mirrorAxis := le_of_not_gt bad
  let r := fun t => Metric.infDist (γ.extend t) mirrorAxis
  have c : Continuous r := (Metric.continuous_infDist_pt _).comp γ.continuous_extend
  have z0 : r 0 = 0 := by simp [r,circle_zero_distance]
  let S := Icc (0:ℝ) 1 ∩ r ⁻¹' {ε}
  have comp : IsCompact S :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage c)
  have hit : ε ∈ r '' Icc 0 1 := intermediate_value_Icc zero_le_one c.continuousOn
    ⟨by rw [z0]; exact ep.le,by simpa [r] using out⟩
  obtain ⟨s,hs,eq⟩ := hit
  obtain ⟨T,⟨ht,b⟩,first⟩ := comp.exists_isMinOn
    (show S.Nonempty from ⟨s,hs,eq⟩) continuous_id.continuousOn
  change r T = ε at b
  have stay (u : ℝ) (hu : u ∈ Icc 0 T) : r u ≤ ε := by
    by_contra! gt
    obtain ⟨v,hv,e⟩ := intermediate_value_Icc hu.1 c.continuousOn
      (show ε ∈ Icc (r 0) (r u) from ⟨z0.le.trans ep.le,gt.le⟩)
    have le : T ≤ v := first (show v ∈ S from ⟨⟨hv.1,hv.2.trans (hu.2.trans ht.2)⟩,e⟩)
    exact gt.ne (by rw [le_antisymm hu.2 (le.trans hv.2),b])
  let τ := fun u : ℝ => max 0 (min u T)
  have mem (u) : τ u ∈ Icc 0 T := ⟨le_max_left _ _,max_le ht.1 (min_le_right _ _)⟩
  have cg : Continuous (fun u => γ.extend (τ u)) := γ.continuous_extend.comp (by unfold τ; fun_prop)
  have start : γ.extend (τ 0) = circle 0 := by simp [τ,ht.1]
  have dom (u) : γ.extend (τ u) ∈ domain := tube_domain small (stay _ (mem u))
  have off (u) : γ.extend (τ u) ∉ range (torusMap R z) := by
    have e := γ.extend_apply (show τ u ∈ Icc 0 1 from Icc_subset_Icc_right ht.2 (mem u))
    rw [e]
    exact hγ _
  obtain ⟨q,lt⟩ := path_radius h cg start dom off T
  change r (τ T) < _ at lt
  rw [show τ T = T by simp [τ,ht.1],b] at lt
  exact (hi q).not_ge lt.le

end PlasmaLean.Circular.Construction.Flow.PhaseData

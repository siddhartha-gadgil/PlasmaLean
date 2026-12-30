/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyUniformCompare
public import PlasmaLean.Design.CircularMovingGraphRelResolvedUniformMarginal

/-! # Using the actual isotropic comparator on a translated cylinder -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Uniform
open Fields MeasureTheory Set Filter Topology Metric Planar Column Sheet Discrepancy.Comparison Lateral
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

open Real Spatial
variable (c : Coordinates) {T L C B : ℝ} {X : Set Space} {f g : Domain → ℝ}

theorem spatial_plateau {K : Set Space} (k : IsCompact K) :
    ∃ ζ : Space → ℝ, ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧
      ∀ z ∈ K, ζ =ᶠ[𝓝 z] (fun _ => 1) := by
  obtain ⟨L,l,h,_⟩ := exists_compact_between k isOpen_univ (subset_univ _)
  obtain ⟨M,m,g,_⟩ := exists_compact_between l isOpen_univ (subset_univ _)
  obtain ⟨ζ,d,_,s,w⟩ := exists_contDiff_support_eq_eq_one_iff (n:=⊤)
    isOpen_interior l.isClosed g
  refine ⟨ζ,d,m.of_isClosed_subset (isClosed_tsupport _) ?_,fun z hz => ?_⟩
  · rw [tsupport,s]
    exact closure_minimal interior_subset m.isClosed
  filter_upwards [mem_interior_iff_mem_nhds.mp (h hz)] with x e
  exact (w x).mp e

theorem exact_test {Y : ℝ × Space → ℝ} (s : ContDiff ℝ 1 Y)
    (d : HasCompactSupport Y) (rad : ∀ t p v, ‖p‖ = ‖v‖ → Y (t,p) = Y (t,v))
    (k : IsCompact X) :
    ∃ χ : Weight, (∀ i, ContDiff ℝ 1 (χ i)) ∧ (∀ i, HasCompactSupport (χ i)) ∧
      Isotropic χ ∧ ∀ i t, ∀ x ∈ X, ∀ p, χ i (t,x,p) = Y (t,p) := by
  obtain ⟨ζ,e,j,q⟩ := spatial_plateau k
  let χ := fun _ : Fin 6 => fun y : ℝ × Point => ζ y.2.1 * Y (y.1,y.2.2)
  refine ⟨χ,fun _ => ((e.of_le (by simp : (1:ℕ∞ω) ≤ (∞ : ℕ∞ω))).comp (by fun_prop :
    ContDiff ℝ 1 (fun y : ℝ × Point => y.2.1))).mul (s.comp (by fun_prop :
      ContDiff ℝ 1 (fun y : ℝ × Point => (y.1,y.2.2)))),?_,?_,?_⟩
  · intro i
    let p : (ℝ × Space) × Space → ℝ × Point := fun y => (y.1.1,y.2,y.1.2)
    have cp : IsCompact (p '' (tsupport Y ×ˢ tsupport ζ)) :=
      (IsCompact.prod d j).image (by unfold p; fun_prop)
    apply cp.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ cp.isClosed
    intro y hy
    have h := mul_ne_zero_iff.mp (show ζ y.2.1 * Y (y.1,y.2.2) ≠ 0 from hy)
    exact ⟨((y.1,y.2.2),y.2.1),⟨subset_tsupport _ h.2,subset_tsupport _ h.1⟩,rfl⟩
  · exact fun _ t x p v h => congrArg (ζ x * ·) (rad t p v h)
  exact fun _ _ x h _ => by simp [χ,(q x h).eq_of_nhds]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Uniform

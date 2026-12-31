/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastSkinLinear

/-! # Thin-target volume control under dilation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Rel.Mild Kernel
open Mild.Pulse Mild.Pulse.Discrepancy.Exterior Mild.Pulse.Exterior
open Mollifier
open scoped Classical
namespace Resolved
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Forms Contract Design.RationalStellarator PolynomialField Vacuum Fields.QSRank
namespace WallPhysical.Fast.Skin
variable {τ β : ℝ}


variable {U V : Set Space} {ℓ r a C : ℝ}

theorem of_layer (g : ∃ C > (0:ℝ), ∀ r ∈ Ioc (0:ℝ) 1,
    volume (thickening r U) ≤ ENNReal.ofReal (C*r)) : Linear U := by
  obtain ⟨C,p,l⟩ := g
  refine ⟨1,one_pos,C,p,?_⟩
  intro r h
  exact ⟨(ENNReal.toReal_mono ENNReal.ofReal_ne_top (l r h)).trans_eq
    (ENNReal.toReal_ofReal (mul_pos p h.1).le),ne_top_of_le_ne_top ENNReal.ofReal_ne_top (l r h)⟩

theorem boundary (g : Cuts.Regular U) : Linear (frontier U) := of_layer g.layer

theorem Linear.mono (g : Linear V) (h : U ⊆ V) : Linear U := by
  obtain ⟨a,p,C,q,u⟩ := g
  refine ⟨a,p,C,q,?_⟩
  intro r k
  have j := thickening_subset_of_subset r h
  exact ⟨(measureReal_mono j (u r k).2).trans (u r k).1,
    ne_top_of_le_ne_top (u r k).2 (measure_mono j)⟩

theorem Linear.union (g : Linear U) (h : Linear V) : Linear (U ∪ V) := by
  obtain ⟨a,p,C,q,u⟩ := g
  obtain ⟨b,y,D,z,v⟩ := h
  refine ⟨min a b,lt_min p y,C+D,add_pos q z,?_⟩
  intro r k
  have x := u r ⟨k.1,k.2.trans (min_le_left ..)⟩
  have w := v r ⟨k.1,k.2.trans (min_le_right ..)⟩
  rw [thickening_union,add_mul]
  exact ⟨(measureReal_union_le ..).trans (add_le_add x.1 w.1),
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨x.2,w.2⟩) (measure_union_le ..)⟩

/-- A reference bound C r through a gives C ℓ² r through a ℓ in SI. -/
theorem scaled (p : 0 < ℓ)
    (u : ∀ s ∈ Ioc (0:ℝ) a, volume.real (thickening s U) ≤ C*s ∧
      volume (thickening s U) ≠ ⊤)
    (j : r ∈ Ioc (0:ℝ) (a*ℓ)) :
    volume.real (thickening r (expand ℓ U)) ≤ C*ℓ^2*r ∧
      volume (thickening r (expand ℓ U)) ≠ ⊤ := by
  have h := u (r/ℓ) ⟨div_pos j.1 p,(div_le_iff₀ p).mpr j.2⟩
  rw [LaunchStress.expand_layer p]
  change volume.real (Dilation.back ℓ ⁻¹' _) ≤ _ ∧ volume (Dilation.back ℓ ⁻¹' _) ≠ ⊤
  rw [Dilation.volume_scale p isOpen_thickening.measurableSet,← Dilation.scaled_region p]
  refine ⟨(mul_le_mul_of_nonneg_left h.1 (pow_pos p 3).le).trans_eq (by field_simp),?_⟩
  exact (Measure.addHaar_smul volume ℓ _).trans_ne
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h.2)

theorem Linear.scaled (h : Linear U) (p : 0 < ℓ) : Linear (expand ℓ U) := by
  obtain ⟨a,z,C,q,u⟩ := h
  exact ⟨a*ℓ,mul_pos z p,C*ℓ^2,by positivity,fun _ j => Skin.scaled p u j⟩

end WallPhysical.Fast.Skin
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

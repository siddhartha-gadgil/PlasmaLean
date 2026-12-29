/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxGap

/-! # Sharp interval readout differs only near the endpoints on the release collar -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Relaxation

namespace Aperture

open Conduction
variable {H h e a b u v t Λ δ : ℝ} {g : ℝ → ℝ}

variable {τ b₀ c ε : ℝ} {d : Device τ b₀}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ)


def margins (S : Set Space) (D a b e : ℝ) : Set Space :=
  S ∩ edge D a e ∪ S ∩ edge D b e

theorem margin_volume {S : Set Space} {D : ℝ} (i : Thin S D a e δ)
    (j : Thin S D b e δ) :
    volume.real (margins S D a b e) ≤ D^2 * (2*δ) := by
  rw [two_mul,mul_add]
  exact (measureReal_union_le _ _).trans (add_le_add i j)

theorem gap_bound (w : Step h e g) (p : 0 < e) (l : |a| ≤ h) (u : |b| ≤ h)
    (he : 0 < ε) (pl : 0 < Λ) (ht : t ∈ Icc (0:ℝ) 10) :
    let D := SI.light*Λ
    let S := margins (collar d.v D (SI.light*13)) D a b e
    ∀ᵐ z, ‖gap r a b (gate g h a b) t z‖ ≤ S.indicator (fun _ => D⁻¹ * cap ε P N L) z := by
  intro D S
  have pd := mul_pos light_pos pl
  filter_upwards [Conduction.off r he ht] with z j
  by_cases m : z ∈ S
  · rw [indicator_of_mem m,gap,← sub_mul,norm_mul]
    exact mul_le_mul (w.difference pd a b _) (flow_bound r he t z)
      (norm_nonneg _) (inv_pos.mpr pd).le
  rw [indicator_of_notMem m]
  by_cases k : z ∈ collar d.v D (SI.light*13)
  · have no : z ∉ edge D a e := fun f => m (Or.inl ⟨k,f⟩)
    have nb : z ∉ edge D b e := fun f => m (Or.inr ⟨k,f⟩)
    have q : gate g h a b (D⁻¹*z 1) = sharp a b (D⁻¹*z 1) :=
      w.matching p l u (t:=Dilation.back D z 1) no nb
    simp only [gap,Conduction.weighted,← show D = SI.light*Λ from rfl,q,
      sub_self,norm_zero,le_refl]
  simp [gap,Conduction.flow,j k]

end Aperture

end Relaxation
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphLayerCover
public import PlasmaLean.Design.CircularMovingGraphLayerCore
public import PlasmaLean.Design.CircularMovingGraphThermalWindow

/-! # Signed rates inside every dilated embedded torus -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation


namespace Persist
open Metric



namespace Flights
open scoped RealInnerProductSpace Classical





open Liouville


variable {G : Vec3 → Vec3} {k : ℝ} {φ : ℝ → Phase → Phase} {U : Set Space}


open scoped NNReal ENNReal






open PhaseData

theorem scaled_core_layer {R z : ℝ → ℝ → ℝ} (emb : EmbeddedTorus R z)
    {L : ℝ} (pl : 0 < L) {S : Set Space} (cp : IsCompact S) (sub : core R z ⊆ S) :
    IsOpen ((fun x => L • x) '' core R z) ∧
      ∃ A : ℝ, 0 ≤ A ∧ LinearLayer ((fun x => L • x) '' core R z) A := by
  let e : Space ≃ₜ Space := Homeomorph.smulOfNeZero L pl.ne'
  have op : IsOpen (core R z) :=
    emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  have o := e.isOpenMap _ op
  obtain ⟨a,K,F,pa,lip,cover⟩ := core_square emb
  refine ⟨o,?_⟩
  have l : LipschitzWith ‖L‖₊ e := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (L • x) (L • y) ≤ ‖L‖ * dist x y
    rw [dist_smul₀]
  apply layer_of_square o ((cp.image e.continuous).isBounded.subset (image_mono sub)) pa
    (l.comp_lipschitzOnWith lip)
  rw [← e.image_frontier,image_comp]
  exact image_mono cover

def PrefixBalance (φ : ℝ → Phase → Phase) (h β δ H : ℝ) (U D : Set Space) :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ en : Bool,
    ∃ g : ℝ → ℝ, (∀ (n : ℕ) t, t ∈ Icc 0 h →
        g (n*h+t) = (forwardMass φ U h n t β en D).toReal) ∧
      LipschitzOnWith (layerRate β en A) g (Ici 0) ∧
      g 0 = (ensemble (Liouville.weight β en)).real (loc ⁻¹' D) ∧
      ∀ T ∈ Icc 0 H, IntervalIntegrable (fun t => -deriv g t) volume 0 T ∧
        (∫ t in (0:ℝ)..T, -deriv g t) = g 0 - g T ∧
        (∫ t in (0:ℝ)..T, -deriv g t) ∈ Icc 0 (δ * g 0)
theorem ThermalHistory.core_rates {L : ℝ} (pl : 0 < L) {S : Set Space}
    (cp : IsCompact S) {h β δ H : ℝ}
    (hist : ThermalHistory φ U ((fun x => L • x) '' S) h β δ H)
    {R z : ℝ → ℝ → ℝ} (emb : EmbeddedTorus R z) (sub : core R z ⊆ S) :
    PrefixBalance φ h β δ H U ((fun x => L • x) '' core R z) := by
  obtain ⟨op,A,pa,layer⟩ := scaled_core_layer emb pl cp sub
  exact ⟨A,pa,fun en => hist.balance en (image_mono sub) op.measurableSet pa layer⟩

end Flights
end Persist
end PlasmaLean.Circular.Construction.Flow

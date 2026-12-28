/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialAmplitude

/-! # SI winding, protected surfaces and weak equilibrium on the operating scale -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Spatial Stress Forms Vacuum Design.RationalStellarator Contract
open PlasmaLean.Design.ShapedWallSheet

namespace Amplitude

/-- The same finite mounts carry the converted section currents, and generate
the SI incident field pointwise, including inside the conductors. -/
theorem family {n : ℕ} {m : Fin n → Mount} {ρ : ℝ} {amps : Fin n → ℝ}
    {P : Space → ℝ} {B : Space → Space}
    (h : SpatialFamily m ρ pulsePermeability amps K P B)
    (he : 0 < ε) {Λ : ℝ} (pl : 0 < Λ) :
    let L := SI.light * Λ
    let d := magneticUnit ε
    let M := fun i => (m i).dilate (mul_pos light_pos pl)
    let I := fun i => (L/d) * amps i
    let J := totalCurrent M (L*ρ) I
    let C := ⋃ i, (M i).tube (L*ρ)
    (∀ i, (∫ p in closedBall (0 : DiskPoint) (L*ρ), (M i).density (L*ρ) (I i) p) = I i) ∧
    I ≠ 0 ∧ J ≠ 0 ∧ 0 < volume (Function.support J) ∧ BoundedWinding (permeability ε) J ∧
    J = d⁻¹ • totalCurrent M (L*ρ) (L • amps) ∧
    VacuumField Cᶜ (volumeField (permeability ε) J) ∧
    volumeField (permeability ε) J =
      d • (volumeField pulsePermeability (totalCurrent m ρ amps) ∘ Dilation.back L) ∧
    Equilibrium Cᶜ (permeability ε) (P ∘ Dilation.back L) (d • (B ∘ Dilation.back L)) := by
  intro L d M I J C
  have hd : 0 < d := magnetic_positive he
  have e : I = d⁻¹ • (L • amps) := by
    ext j
    simp [I,div_eq_mul_inv,mul_assoc,mul_left_comm]
  have j : J = d⁻¹ • totalCurrent M (L*ρ) (L • amps) := by
    unfold J
    rw [e,winding]
  obtain ⟨loop,clear,_,cuts,nz,jnz,pv,_,_,_,_,_,_,_,eq,q⟩ := h L (mul_pos light_pos pl)
  have hp : d^2*pulsePermeability = permeability ε := magnetic_match he
  refine ⟨?_,?_,?_,?_,bounded_winding M clear _ I,j,
    (finite_vacuum (μ := permeability ε) loop clear I).2.2.2.1,?_,?_⟩
  · intro i
    rw [e]
    simp only [Pi.smul_apply,smul_eq_mul,Mount.density,mul_div_assoc,integral_const_mul]
    simpa only [Mount.density,mul_div_assoc,integral_const_mul] using congrArg (d⁻¹ * ·) (cuts i)
  · rw [e]
    exact smul_ne_zero (inv_ne_zero hd.ne') nz
  · rw [j]
    exact smul_ne_zero (inv_ne_zero hd.ne') jnz
  · rw [j,Function.support_const_smul_of_ne_zero d⁻¹ _ (inv_ne_zero hd.ne')]
    exact pv
  · rw [j,← hp,incident hd]
    exact congrArg (d • ·) (funext eq)
  · rw [← hp]
    exact equilibrium hd pulsePermeability_pos q

/-- The protected surfaces and zero-current threshold require no change. -/
theorem transform {B : Space → Space} {S : Set SurfaceData} {ι : ℝ}
    (h : ∀ μ : ℝ, 0 < μ → EmbeddedCurrentFreeTransform μ B S 0 ι) (he : 0 < ε) :
    EmbeddedCurrentFreeTransform (permeability ε) (magneticUnit ε • B) S 0 ι :=
  embeddedCurrentFreeTransform_smul_zero (magnetic_positive he)
    (h _ (by rw [← magnetic_match he]; exact mul_pos (sq_pos_of_pos (magnetic_positive he)) pulsePermeability_pos))

end Amplitude

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

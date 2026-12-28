/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialCanonicalWall

/-! # Enclosed currents in the magnetic launch field in SI units -/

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

open Bath.Burn.Retain PlasmaLean.Contract



open Spatial Stress Forms
open scoped RealInnerProductSpace

namespace Amplitude

variable {L : ℝ}

/-- The SI current measured around a dilated loop scales in the same way
as the physical winding amperage, even at a pressure interface. -/
theorem period (he : 0 < ε) (pl : 0 < L) {J : AnglePoint → Space}
    {B G : Space → Space} (face : ∀ z, B (J z) = G (J z)) (φ : ℝ) :
    meridional (L • J) (magneticUnit ε • (B ∘ Dilation.back L)) φ / permeability ε =
      L / magneticUnit ε * (meridional J G φ / pulsePermeability) := by
  have ap (A : AnglePoint →L[ℝ] Space) (y : AnglePoint) : (L • A) y = L • A y := rfl
  have q : meridional (L • J) (magneticUnit ε • (B ∘ Dilation.back L)) φ =
      magneticUnit ε * (L * meridional J G φ) := by
    simp only [meridional,fderiv_const_smul_field,Pi.smul_apply,Dilation.back,Function.comp_apply,
      inv_smul_smul₀ pl.ne',face,ap,
      real_inner_smul_left,real_inner_smul_right,intervalIntegral.integral_const_mul]
    exact mul_left_comm _ _ _
  rw [q,← magnetic_match he]
  have hd := magnetic_positive he
  have hp := pulsePermeability_pos
  field_simp

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D W : Set Space} {p q b C τ : ℝ}

theorem traces (w : WallData v H pulsePermeability p q b i o U V D W Ψ C) :
    (∀ z, v.field H (torusMap v.R v.z z) = v.G (torusMap v.R v.z z)) ∧
    (∀ z, v.field H (torusMap v.S v.w z) = (H + v.correction.Y) (torusMap v.S v.w z)) := by
  have outside (r s : ℝ → ℝ → ℝ) (z : AnglePoint) : torusMap r s z ∉ core r s :=
    fun h => pathComponentIn_subset h (mem_range_self z)
  constructor
  · intro z
    have mem : torusMap v.R v.z z ∈ closure (core v.R v.z) := by
      rw [← w.first,← w.inner,← Ψ.image_closure,i.closure_core_eq w.ref.oi]
      exact ⟨_,Or.inr (mem_range_self z),rfl⟩
    simp [TraceVacuum.field,outside,v.nested mem]
  · intro z
    have n : torusMap v.S v.w z ∉ core v.R v.z := fun h => outside _ _ z (v.dom.nested h)
    simp [TraceVacuum.field,n,outside]

/-- Zero net current around the entire plasma is distinct from the circulation
around just the inner sheet. Only the latter has the indicated nonzero scale. -/
theorem enclosed (w : WallData v H pulsePermeability p q b i o U V D W Ψ C)
    (he : 0 < ε) (pl : 0 < L)
    (inner : ∀ φ, |meridional (torusMap v.R v.z) v.G φ / pulsePermeability| ∈ Ioo 0 τ)
    (outer : ZeroPeriod (torusMap v.S v.w) (H + v.correction.Y)) :
    let B := magneticUnit ε • (v.field H ∘ Dilation.back L)
    ZeroPeriod (L • torusMap v.S v.w) B ∧
    ∀ φ, |meridional (L • torusMap v.R v.z) B φ / permeability ε| ∈
      Ioo 0 (L / magneticUnit ε * τ) := by
  obtain ⟨u,z⟩ := traces w
  have pos := div_pos pl (magnetic_positive he)
  constructor
  · intro φ
    have eq := period he pl z φ
    rw [show meridional _ _ φ = 0 from outer φ,zero_div,mul_zero] at eq
    have pm : 0 < permeability ε := (magnetic_match he) ▸ mul_pos (pow_pos (magnetic_positive he) 2)
      pulsePermeability_pos
    exact (div_eq_zero_iff.mp eq).resolve_right pm.ne'
  · intro φ
    rw [period he pl u,abs_mul,abs_of_pos pos]
    exact ⟨mul_pos pos (inner φ).1,mul_lt_mul_of_pos_left (inner φ).2 pos⟩

/-- On a fixed reference device, the enclosed current of just the first
pressure sheet grows without bound under successive dilations. This rules
out inferring a uniform inner-sheet current bound from a small base period. -/
theorem inner_unbounded (w : WallData v H pulsePermeability p q b i o U V D W Ψ C)
    (he : 0 < ε) (φ : ℝ) (small : 0 < |meridional (torusMap v.R v.z) v.G φ / pulsePermeability|) :
    Tendsto (fun L : ℝ => |meridional (L • torusMap v.R v.z)
      (magneticUnit ε • (v.field H ∘ Dilation.back L)) φ / permeability ε|) atTop atTop := by
  let a := |meridional (torusMap v.R v.z) v.G φ / pulsePermeability|
  have t : Tendsto (fun L : ℝ => L * ((magneticUnit ε)⁻¹ * a)) atTop atTop :=
    tendsto_id.atTop_mul_const (mul_pos (inv_pos.mpr (magnetic_positive he)) small)
  apply t.congr'
  filter_upwards [eventually_gt_atTop 0] with L pl
  rw [period he pl (traces w).1,abs_mul,abs_of_pos (div_pos pl (magnetic_positive he)),
    div_eq_mul_inv, mul_assoc]

end Amplitude

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialExteriorPeriodRegion

/-! # Zero exterior poloidal circulation on the full kinetic pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract

open Spatial Stress Forms
open scoped RealInnerProductSpace

open Vacuum CoilControl.SmoothBoundary Real
open scoped ContDiff Interval
open MeteredRun
namespace ExteriorPeriod

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V D W : Set Space}
    {μ p₁ p₂ β C₁ δ : ℝ}

variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

/-- In the protected part of the exterior there is no populated kinetic
cell. This is an almost-everywhere statement in space on *every* time
slice. It includes both the four observed thermal populations and the
complete charge-weighted source. -/
theorem empty (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)
    (op : IsOpen W) (pl : 0 < Λ) {t : ℝ} (ht : t ∈ Icc 0 10) :
    ∀ᵐ z ∂volume.restrict (region v W (SI.light*Λ)),
      Operation.restore r.cells t z = 0 ∧ r.system.current t z = 0 ∧
      Discrepancy.Exterior.cellFlow masses (charges (chargeUnit ε))
        (Operation.restore r.cells t z) = 0 := by
  have hc := r.clear.si.clear t ht
  rw [CompleteRun.scale_preimage,CompleteRun.scale_preimage] at hc
  have m := (region_open v op (mul_pos light_pos pl)).measurableSet
  filter_upwards [ae_restrict_of_ae hc,ae_restrict_mem m] with z hz he
  have h : z ∉ MeteredRun.collar v (SI.light*Λ) (SI.light*13) :=
    fun k => he.2 (cthickening_mono (mul_le_mul_of_nonneg_left
      (by norm_num : (13:ℝ) ≤ 23) light_pos.le) _ k)
  have e := (hz (collar_iff.mp h).1 (collar_iff.mp h).2).outside
    (fun h => he.1.2 (subset_closure h))
  refine ⟨e,?_,?_⟩
  · have a := Operation.vacant r.certified.thermal e
    simp [SI.System.current,a.quiet]
  rw [e,Discrepancy.Exterior.cellFlow]
  apply integral_eq_zero_of_ae
  filter_upwards [Lp.coeFn_zero ℝ 1 Species.μ] with p hp
  rw [hp,Pi.zero_apply,zero_smul]
  rfl

/-- Spatial vacuum equations hold classically in this open region for
the same representative that realizes the full pulse. -/
theorem spatial (u : r.Undisturbed) (w : WallData v H μ p₁ p₂ β i o U V D W Ψ C₁)
    (pl : 0 < Λ) {t : ℝ} (ht : t ∈ Icc 0 10) :
    VacuumField (region v W (SI.light*Λ)) (r.system.B t) := by
  refine vacuum_restrict (d:=SI.light*Λ) (k:=magneticUnit ε) (exterior_vacuum w)
    (region_open v w.wall.op (mul_pos light_pos pl)) (fun _ h => h.1) ?_
  intro z hz
  exact (u.2 t ht z hz.2).2.trans (congrArg (magneticUnit ε • ·) (field_eq v H hz.1.2))

/-- Both the electric field and the displacement current vanish locally.
Within-interval derivatives include the two one-sided endpoint statements. -/
theorem static (u : r.Undisturbed) {t : ℝ} (ht : t ∈ Icc 0 10) {z : Space}
    (hz : z ∈ region v W (SI.light*Λ)) :
    r.system.E t z = 0 ∧ r.system.B t z = r.system.B 0 z ∧
    HasDerivWithinAt (fun s => r.system.E s z) 0 (Icc 0 10) t ∧
    HasDerivWithinAt (fun s => r.system.B s z) 0 (Icc 0 10) t := by
  have eq (s : ℝ) (hs : s ∈ Icc 0 10) := u.2 s hs z hz.2
  refine ⟨(eq t ht).1,?_,(hasDerivWithinAt_const t _ (0 : Space)).congr
    (fun s hs => (eq s hs).1) (eq t ht).1,?_⟩
  · rw [u.1.2]
    exact (eq t ht).2
  exact (hasDerivWithinAt_const t _
    (magneticUnit ε • v.field H (Dilation.back (SI.light*Λ) z))).congr
    (fun s hs => (eq s hs).2) (eq t ht).2

private theorem period_congr {J : AnglePoint → Space} {B G : Space → Space}
    (eq : ∀ q, B (J q) = G (J q)) (zero : ZeroPeriod J G) :
    ZeroPeriod J B := by
  intro φ
  simp only [eq]
  exact zero φ

/-- At every time, every poloidal period of every torus in the fixed band
vanishes. The integrals use only the smooth part of the actual field. -/
theorem period (h : Strip v W o Ψ δ) (w : WallData v H μ p₁ p₂ β i o U V D W Ψ C₁)
    (ch : Continuous H) (zero : ZeroPeriod (torusMap v.S v.w) (H + v.correction.Y))
    (u : r.Undisturbed) (he : 0 < ε) (pl : 0 < Λ)
    (clear : Clear v W o Ψ δ (SI.light*Λ))
    {t : ℝ} (ht : t ∈ Icc 0 10) {a : ℝ} (ha : a ∈ Icc (δ/2) δ) :
    ZeroPeriod ((SI.light*Λ) • offset o Ψ a) (r.system.B t) := by
  have ha' : a ∈ Ioc 0 δ := ⟨(half_pos h.pos).trans_le ha.1,ha.2⟩
  have face (q : AnglePoint) : v.field H (offset o Ψ a q) =
      (H + v.correction.Y) (offset o Ψ a q) :=
    field_eq v H (h.exterior a ha' q).2
  refine period_congr (G := magneticUnit ε • (v.field H ∘ Dilation.back (SI.light*Λ)))
    (fun q => (u.2 t ht _ (clear a ha q).2).2) ?_
  intro φ
  have e := Amplitude.period he (mul_pos light_pos pl) face φ
  rw [show meridional _ _ φ = 0 from h.launch w ch zero ha' φ,zero_div,mul_zero] at e
  have pm : 0 < permeability ε := (magnetic_match he) ▸
    mul_pos (pow_pos (magnetic_positive he) 2) pulsePermeability_pos
  exact (div_eq_zero_iff.mp e).resolve_right pm.ne'

/-- Equality as weak fields alone does not prescribe loop integrals.
A representative continuous on this exterior gives the same answer. -/
theorem continuous_period (h : Strip v W o Ψ δ)
    (w : WallData v H μ p₁ p₂ β i o U V D W Ψ C₁)
    (ch : Continuous H) (zero : ZeroPeriod (torusMap v.S v.w) (H + v.correction.Y))
    (u : r.Undisturbed) (he : 0 < ε) (pl : 0 < Λ)
    (clear : Clear v W o Ψ δ (SI.light*Λ))
    {t : ℝ} (ht : t ∈ Icc 0 10) {a : ℝ} (ha : a ∈ Icc (δ/2) δ)
    {F : Space → Space} (cf : ContinuousOn F (region v W (SI.light*Λ)))
    (ae : F =ᵐ[volume.restrict (region v W (SI.light*Λ))] r.system.B t) :
    ZeroPeriod ((SI.light*Λ) • offset o Ψ a) F := by
  have vac := spatial u w pl ht
  have e := Measure.eqOn_of_ae_eq ae cf vac.contDiffOn.continuousOn
    (by rw [vac.isOpen.interior_eq]; exact subset_closure)
  exact period_congr (fun q => e (clear a ha q)) (period h w ch zero u he pl clear ht ha)

end ExteriorPeriod
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

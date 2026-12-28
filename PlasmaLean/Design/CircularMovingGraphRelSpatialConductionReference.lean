/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionAxis

/-! # Large-dilation probes closed near the plasma -/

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
open Fields.QSRank MaxwellGroup Discrepancy.Rays.Maxwell.Actual
namespace Conduction


variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V D W : Set Space}
    {μ p₁ p₂ β C₁ δ : ℝ}
variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

/-- A smooth compact extension of a local cut over the plasma.
Its curl is allowed to be nonzero only beyond a fixed buffer. -/
structure Reference (v : TraceVacuum l j A₀ B₀ D₀ E₀) (W : Set Space)
    (G A : Space → Space) (δ : ℝ) : Prop where
  regular : ContDiff ℝ 2 A
  compact : HasCompactSupport A
  supp : ∀ z ∉ W, A z = 0
  agrees : ∀ z ∈ cthickening δ (closure (core v.S v.w)),
    A z = G z ∧ fieldCurl A z = 0

variable {G A : Space → Space}

/-- The carrier of the conduction source and displacement field is
covered simultaneously for the entire pulse. -/
def carrier (v : TraceVacuum l j A₀ B₀ D₀ E₀) (Λ : ℝ) :=
  cthickening 23 (Dilation.back Λ ⁻¹' closure (core v.S v.w))

theorem carrier_contains (v : TraceVacuum l j A₀ B₀ D₀ E₀)
    {Λ : ℝ} (pl : 0 < Λ) : MeteredRun.collar v Λ 23 ⊆ carrier v Λ := by
  apply cthickening_subset_of_subset
  rw [← closure_scale pl]
  exact union_subset (frontier_subset_closure.trans
    (closure_mono (preimage_mono v.dom.nested))) frontier_subset_closure

theorem scale_regular (c : ContDiff ℝ 2 A) (d : ℝ) :
    ContDiff ℝ 2 (scale d A) :=
  (contDiff_const (c := d⁻¹)).smul (c.comp (by unfold Dilation.back; fun_prop : ContDiff ℝ 2 (Dilation.back d)))

theorem scale_compact (k : HasCompactSupport A) (pl : 0 < Λ) :
    HasCompactSupport (scale Λ A) :=
  (k.comp_homeomorph
    (Homeomorph.smulOfNeZero Λ⁻¹ (inv_ne_zero pl.ne') : Space ≃ₜ Space)).smul_left
      (f := fun _ => Λ⁻¹)

theorem scale_curl (d : ℝ) (A : Space → Space) (z : Space) :
    fieldCurl (scale d A) z = d⁻¹ • d⁻¹ • fieldCurl A (Dilation.back d z) := by
  have f : fderiv ℝ (scale d A) z =
      d⁻¹ • d⁻¹ • fderiv ℝ A (Dilation.back d z) := by
    change fderiv ℝ (d⁻¹ • (A ∘ Dilation.back d)) z = _
    rw [fderiv_const_smul_field,Pi.smul_apply]
    exact congrArg (fun a : Space →L[ℝ] Space => d⁻¹ • a) (fderiv_comp_smul d⁻¹)
  rw [fieldCurl,f,CylAlgebra.curlOp_smul,CylAlgebra.curlOp_smul]
  rfl

theorem carrier_eventually (v : TraceVacuum l j A₀ B₀ D₀ E₀) (pδ : 0 < δ) :
    ∀ᶠ Λ : ℝ in atTop, carrier v Λ ⊆
      Dilation.back Λ ⁻¹' cthickening δ (closure (core v.S v.w)) := by
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (23/δ)] with Λ pl h
  have e := (div_le_iff₀ pδ).mp h
  rw [← Operation.closed_scale pl]
  exact cthickening_mono e _

/-- Hold the reference test fixed during dilation. -/
theorem Reference.ready (h : Reference v W G A δ) (pl : 0 < Λ)
    (sub : carrier v Λ ⊆ Dilation.back Λ ⁻¹' cthickening δ (closure (core v.S v.w))) :
    Probe v Λ (scale Λ A) ∧ EqOn (scale Λ A) (scale Λ G) (carrier v Λ) := by
  have ag := h.agrees
  refine ⟨⟨scale_regular h.regular _,scale_compact h.compact pl,?_⟩,?_⟩
  · intro z hz
    have mem : z ∈ carrier v Λ := by
      rcases hz with i|i
      · exact self_subset_cthickening _ (subset_closure i)
      exact carrier_contains v pl i
    rw [scale_curl,(ag _ (sub mem)).2,smul_zero,smul_zero]
  intro z hz
  rw [scale,scale,(ag _ (sub hz)).1]

/-- Smooth extension and cutoff for a closed test on a neighborhood
of the entire launch plasma. -/
theorem reference_exists {Ω : Set Space} (op : IsOpen Ω)
    (ws : Ω ⊆ W) (sub : closure (core v.S v.w) ⊆ Ω) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ G : Space → Space,
      ContDiffOn ℝ 2 G Ω → (∀ z ∈ Ω, fieldCurl G z = 0) →
      ∃ A, Reference v W G A δ := by
  let K := closure (core v.S v.w)
  obtain ⟨δ,pδ,hδ⟩ := v.dom.co.exists_cthickening_subset_open op sub
  obtain ⟨χ,smooth,_,supp,one⟩ := exists_contDiff_support_eq_eq_one_iff (n := 2)
    isOpen_thickening isClosed_cthickening
    (cthickening_subset_thickening' pδ (half_lt_self pδ) K)
  have sk : tsupport χ ⊆ cthickening δ K := by
    unfold tsupport
    rw [supp]
    exact closure_minimal (thickening_subset_cthickening _ _) isClosed_cthickening
  have ck : HasCompactSupport χ :=
    v.dom.co.cthickening.of_isClosed_subset (isClosed_tsupport χ) sk
  refine ⟨δ/2/2,half_pos (half_pos pδ),?_⟩
  intro G sm curl
  refine ⟨χ • G,contDiff_iff_contDiffAt.mpr ?_,ck.smul_right,?_,?_⟩
  · intro z
    by_cases hz : z ∈ Ω
    · exact (show ContDiff ℝ 2 χ by simpa using smooth).contDiffAt.smul
        (sm.contDiffAt (op.mem_nhds hz))
    apply (contDiffAt_const (c := (0:Space))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp
      (show z ∉ tsupport χ from fun h => hz (hδ (sk h)))] with y hy
    simp [show χ y = 0 from hy]
  · intro z hz
    have e : z ∉ tsupport χ := fun h => hz (ws (hδ (sk h)))
    change χ z • G z = 0
    rw [image_eq_zero_of_notMem_tsupport e,zero_smul]
  intro z hz
  have m : z ∈ thickening (δ/2) K :=
    cthickening_subset_thickening' (half_pos pδ) (half_lt_self (half_pos pδ)) K hz
  have e : χ • G =ᶠ[𝓝 z] G := by
    filter_upwards [isOpen_thickening.mem_nhds m] with y hy
    simp [(one y).mp (thickening_subset_cthickening _ _ hy)]
  have here := hδ (cthickening_mono (half_le_self pδ.le) K
    (thickening_subset_cthickening _ _ m))
  exact ⟨e.self_of_nhds,by rw [fieldCurl,e.fderiv_eq]; exact curl _ here⟩

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

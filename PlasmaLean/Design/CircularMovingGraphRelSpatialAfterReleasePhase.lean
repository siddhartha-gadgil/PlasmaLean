/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialAfterRelease

/-! # Comparison of the actual six-species distributions on two released trajectories -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {tol alt : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Spatial

variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
  {rate : Fin 6 → ℝ → ℝ} {W : Set Space}

open MaxwellGroup Column
namespace MeteredRun

variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)

open Rel.Kernel.Local.Reaction

/-- Physical position, with the six momentum densities still expressed in
units of the reference electron density. -/
def phase (t : ℝ) (z : Space) : Cell := Operation.restore r.cells t z

def phaseCap (P : Parameters) (N L : ℝ) :=
  Species.μ.real (allSlots L) * (P.A+10*N)

theorem phase_meas (t : ℝ) : AEStronglyMeasurable (r.phase t) volume :=
  (r.traces.meas.comp_measurable
    (show Measurable (fun z => (t,Spatial.back z)) by unfold Spatial.back; fun_prop)
      ).aestronglyMeasurable

theorem phase_bound (t : ℝ) (z : Space) : ‖r.phase t z‖ ≤ phaseCap P N L := by
  have h := r.traces.box t (Spatial.back z)
  have b := integralTest_bound (φ := fun _ => (1:ℝ)) h
    (r.traces.support t (Spatial.back z)) (C := 1) (fun _ _ => by simp)
  have e : ‖r.phase t z‖ = integralTest (fun _ => 1) (r.phase t z) := by
    rw [L1.norm_eq_integral_norm,integralTest]
    apply integral_congr_ae
    filter_upwards [h] with p hp
    rw [mul_one]
    exact Real.norm_of_nonneg hp.1
  rw [e]
  refine (le_abs_self _).trans ?_
  rw [mul_one,Real.norm_eq_abs] at b
  exact b

theorem phase_off {t : ℝ} (ht : t ∈ Icc 0 10) :
    ∀ᵐ z ∂volume, z ∉ collar v (SI.light*Λ) (SI.light*13) →
      SI.System.Split (Dilation.back (SI.light*Λ) ⁻¹' core v.R v.z)
        (Dilation.back (SI.light*Λ) ⁻¹' core v.S v.w)
        (r.phase t z = (inventory x).cell t) (r.phase t z = (inventory y).cell t)
        (r.phase t z = 0) z := by
  have h := r.clear.si.clear t ht
  rw [CompleteRun.scale_preimage,CompleteRun.scale_preimage] at h
  exact h.mono fun _ hz e => hz (collar_iff.mp e).1 (collar_iff.mp e).2

variable {a' : Rel.Kernel.Preparation} {c' ε' : ℝ} {H' : Space → Space}
    {x' : Rel.Kernel.Zone a' c' 1} {y' : Rel.Kernel.Zone a' c' 0.9}
    {P' : Parameters} {P₀' R' N' Q' L' C' : ℝ} {s' : Sensors}
    {rate' : Fin 6 → ℝ → ℝ} {W' : Set Space}
    (u : MeteredRun v H' x' y' ε' P' P₀' R' N' Q' L' s' rate' W' C' Λ alt)

/-- The only bulk error is the difference of the two homogeneous inventories.
In particular no change of scattering coefficients alone contributes a bulk term. -/
def zoneGap (x : Rel.Kernel.Zone a c 1) (y : Rel.Kernel.Zone a c 0.9)
    (x' : Rel.Kernel.Zone a' c' 1) (y' : Rel.Kernel.Zone a' c' 0.9) (t : ℝ) :=
  max (‖(inventory x).cell t - (inventory x').cell t‖^2)
    (‖(inventory y).cell t - (inventory y').cell t‖^2)

theorem phase_comparison {t : ℝ} (ht : t ∈ Icc 0 10) :
    ∀ᵐ z ∂volume, z ∉ collar v (SI.light*Λ) (SI.light*13) →
      ‖r.phase t z - u.phase t z‖^2 ≤
        (Dilation.back (SI.light*Λ) ⁻¹' core v.S v.w).indicator
          (fun _ => zoneGap x y x' y' t) z := by
  filter_upwards [r.phase_off ht,u.phase_off ht] with z f g e
  specialize f e
  specialize g e
  by_cases w : z ∈ Dilation.back (SI.light*Λ) ⁻¹' core v.S v.w
  · rw [indicator_of_mem w]
    by_cases i : z ∈ Dilation.back (SI.light*Λ) ⁻¹' core v.R v.z
    · rw [f.first i,g.first i]
      exact le_max_left _ _
    rw [f.second w i,g.second w i]
    exact le_max_right _ _
  rw [indicator_of_notMem w,f.outside w,g.outside w,sub_self,norm_zero]
  norm_num

private theorem mixed_estimate {E : Type} [NormedAddCommGroup E] {f : Space → E}
    {D bad : Set Space} {d k M δ : ℝ} (pd : 0 < d)
    (md : MeasurableSet D) (cp : IsCompact (closure D))
    (mb : MeasurableSet bad) (fb : volume bad ≠ ⊤) (size : volume.real bad ≤ M*d^2)
    (mf : AEStronglyMeasurable f volume) (bound : ∀ z, ‖f z‖ ≤ k)
    (pδ : 0 ≤ δ) (off : ∀ᵐ z ∂volume, z ∉ bad →
      ‖f z‖^2 ≤ (Dilation.back d ⁻¹' D).indicator (fun _ => δ) z) :
    MemLp f 2 volume ∧ (∫ z, ‖f z‖^2) / d^3 ≤ volume.real D * δ + k^2*M/d := by
  let R := Dilation.back d ⁻¹' D
  have mr := md.preimage (show Measurable (Dilation.back d) by unfold Dilation.back; fun_prop)
  have fr : volume R ≠ ⊤ := measure_ne_top_of_subset subset_closure
    (Dilation.scale_compact pd cp).measure_lt_top.ne
  let F := R.indicator (fun _ => δ)
  let G := bad.indicator (fun _ : Space => k^2)
  have i : Integrable F volume := (integrable_indicator_iff mr).mpr (integrableOn_const fr)
  have j : Integrable G volume := (integrable_indicator_iff mb).mpr (integrableOn_const fb)
  have a : ∀ᵐ z ∂volume, ‖f z‖^2 ≤ (F+G) z := by
    filter_upwards [off] with z h
    rw [Pi.add_apply]
    by_cases e : z ∈ bad
    · rw [show G z = k^2 from indicator_of_mem e _]
      exact (pow_le_pow_left₀ (norm_nonneg _) (bound z) _).trans
        (le_add_of_nonneg_left (indicator_nonneg (fun _ _ => pδ) _))
    rw [show G z = 0 from indicator_of_notMem e _,add_zero]
    exact h e
  have l : Integrable (fun z => ‖f z‖^2) volume := by
    apply (i.add j).mono' (mf.norm.pow 2)
    filter_upwards [a] with z hz
    change ‖‖f z‖^2‖ ≤ (F+G) z
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  refine ⟨(memLp_two_iff_integrable_sq_norm mf).mpr l,?_⟩
  have b := integral_mono_ae l (i.add j) a
  simp only [Pi.add_apply,integral_add i j] at b
  unfold F G R at b
  rw [integral_indicator mr,integral_indicator mb,setIntegral_const,setIntegral_const,
    smul_eq_mul,smul_eq_mul,Dilation.volume_scale pd md] at b
  refine (div_le_div_of_nonneg_right (b.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right size (sq_nonneg _)))) (pow_nonneg pd.le 3)).trans_eq ?_
  field_simp

/-- Uniform comparison of complete distributions. The norm sums the absolute
differences over all species and momenta before integrating its square over
physical position. Each trajectory may have its own preparation, cutoff,
angular law, sensors, field representatives and sample. -/
theorem phase_estimate {B bad : Set Space} {M : ℝ} (pl : 0 < Λ)
    (w : Tube (core v.R v.z) (core v.S v.w) B (SI.light*23) M (SI.light*Λ) bad)
    {t : ℝ} (ht : t ∈ Icc 0 10) :
    let d := SI.light*Λ
    let f := r.phase t - u.phase t
    MemLp f 2 volume ∧ (∫ z, ‖f z‖^2) / d^3 ≤
      volume.real (core v.S v.w) * zoneGap x y x' y' t +
      (phaseCap P N L + phaseCap P' N' L')^2 * M / d := by
  exact mixed_estimate (mul_pos light_pos pl) v.dom.oo.measurableSet v.dom.co
    w.measurable w.finite w.size ((r.phase_meas t).sub (u.phase_meas t))
    (fun z => (norm_sub_le _ _).trans (add_le_add (r.phase_bound t z) (u.phase_bound t z)))
    (le_max_of_le_left (sq_nonneg _)) ((r.phase_comparison u ht).mono fun _ h q =>
      h fun m => q (collar_subset w (by norm_num : (13:ℝ) ≤ 23) m))

/-- A common pair of radial inventories eliminates the entire bulk error.
No uniqueness of the selected nonlinear history is needed. -/
theorem uniform_phase (v : TraceVacuum l j A₀ B₀ D₀ E₀) {B : Set Space}
    (reg : Regular B) (ba : closure B ⊆ core v.R v.z) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ Λ : ℝ in atTop,
      ∀ {a : Rel.Kernel.Preparation} {c : ℝ} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
        {P P' : Parameters} {H H' : Space → Space} {W W' : Set Space}
        {ε P₀ R N Q L C ε' P₀' R' N' Q' L' C' tol alt : ℝ} {s s' : Sensors}
        {rate rate' : Fin 6 → ℝ → ℝ}
        (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)
        (u : MeteredRun v H' x y ε' P' P₀' R' N' Q' L' s' rate' W' C' Λ alt),
        ∀ t ∈ Icc (0:ℝ) 10,
          SquareBound univ (SI.light*Λ) ((phaseCap P N L + phaseCap P' N' L')^2 * M)
            (r.phase t - u.phase t) := by
  obtain ⟨M,p,g⟩ := common_collar v reg ba
  refine ⟨M,p,?_⟩
  filter_upwards [g,eventually_gt_atTop 0] with Λ k pl
  intro a c x y P P' H H' W W' ε P₀ R N Q L C ε' P₀' R' N' Q' L' C' tol alt s s' rate rate' r u t ht
  obtain ⟨bad,w⟩ := k
  simpa only [SquareBound,Measure.restrict_univ,zoneGap,sub_self,norm_zero,
    zero_pow (by norm_num : 2 ≠ 0),max_self,mul_zero,zero_add] using r.phase_estimate u pl w ht

end MeteredRun
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

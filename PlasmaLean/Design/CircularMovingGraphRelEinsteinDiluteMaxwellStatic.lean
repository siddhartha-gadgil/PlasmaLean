/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinDiluteMaxwellTrace

/-! # The vacuum contribution to the magnetic divergence law -/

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
open scoped ContDiff ENNReal


namespace DiluteMaxwell

open Bath.Burn.Rel.Einstein Grey

open Fields.QSRank Discrepancy.Rays.Maxwell
open scoped Interval

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {pr : Rel.Kernel.Preparation} {a c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone pr c 1} {y : Rel.Kernel.Zone pr c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract

open Spatial Stress Forms
open scoped RealInnerProductSpace

open Vacuum CoilControl.SmoothBoundary Real
open MeteredRun
open MaxwellGroup Discrepancy.Rays.Maxwell.Actual


variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V D W : Set Space}
    {μ p₁ p₂ β C₁ δ : ℝ}
variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

theorem background (w : WallData v H μ p₁ p₂ β i o U V D W Ψ C₁) (Λ : ℝ) :
    VacuumField (Dilation.back Λ ⁻¹' W) (H ∘ Dilation.back Λ) := by
  obtain ⟨Ω,h,sub,_⟩ := w.pressure.2.2.1
  have m : MapsTo (Dilation.back Λ) (Dilation.back Λ ⁻¹' W) Ω :=
    fun _ hx => sub (interior_subset (w.wall.inside (subset_closure hx)))
  exact vacuum_restrict (k := 1) h (w.wall.op.preimage (by unfold Dilation.back; fun_prop)) m
    (by rw [one_smul]; exact Set.eqOn_refl _ _)

theorem magnetic_integrable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)
    (w : WallData v H μ p₁ p₂ β i o U V D W Ψ C₁) (t : ℝ) :
    LocallyIntegrableOn (basisB r t) (Dilation.back Λ ⁻¹' W) volume := by
  have e := background w Λ
  exact (((Lp.memLp (wave r t)).continuousLinearMap_comp readB).locallyIntegrable
    (by norm_num)).locallyIntegrableOn _ |>.add
      (e.contDiffOn.continuousOn.locallyIntegrableOn e.isOpen.measurableSet)

theorem model_zero (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)
    (w : WallData v H μ p₁ p₂ β i o U V D W Ψ C₁) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 10)
    {f : Space → ℝ} (cf : ContDiff ℝ ∞ f) (kf : HasCompactSupport f)
    (sub : tsupport f ⊆ Dilation.back Λ ⁻¹' W) :
    (∫ z, fderiv ℝ f z (basisB r t z)) = 0 := by
  have c := cf.continuous_fderiv (by simp)
  have d := c.memLp_of_hasCompactSupport (p := 2) (μ := volume) (kf.fderiv ℝ)
  have h := (Lp.memLp (wave r t)).continuousLinearMap_comp readB
  have k : Integrable (fun z => fderiv ℝ f z (readB (wave r t z))) :=
    (d.norm.integrable_mul h.norm).mono'
      ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (d.aestronglyMeasurable.prodMk h.aestronglyMeasurable))
      (ae_of_all _ (fun _ => ContinuousLinearMap.le_opNorm _ _))
  obtain ⟨g,l⟩ := (constant_equilibrium (background w Λ) 1 1).1 f
    (cf.of_le (by simp)) kf sub
  change Integrable (fun z => fderiv ℝ f z (H (Dilation.back Λ z))) at g
  change (∫ z, fderiv ℝ f z (H (Dilation.back Λ z))) = 0 at l
  simp only [basisB,map_add]
  rw [integral_add k g,l,solenoidal r ht cf kf,add_zero]

theorem pull_magnetic (ha : 0 < a) (op : IsOpen W)
    (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 10) :
    (fun y => (magneticUnit ε/a^2) • basisB r t (Dilation.back (span a) y)) =ᵐ[
      volume.restrict (vessel a Λ W)] magnetic a r (a^2*t) := by
  have h := span_pos ha
  have q := Measure.quasiMeasurePreserving_smul (volume : Measure Space)
    (inv_ne_zero h.ne')
  rw [Filter.EventuallyEq,ae_restrict_iff' (vessel_open op).measurableSet]
  filter_upwards [q.ae (fields_at ha r ht)] with y g hy
  have z : (span a)⁻¹ • y ∈ Dilation.back Λ ⁻¹' W :=
    (inside ha _).mp (by rw [smul_inv_smul₀ h.ne']; exact hy)
  have i := (g z).2
  rw [smul_inv_smul₀ h.ne'] at i
  exact i.symm

theorem pull_domain (ha : 0 < a) (Λ : ℝ) (W : Set Space) :
    Dilation.back (span a) ⁻¹' (Dilation.back Λ ⁻¹' W) = vessel a Λ W := by
  ext z
  change (span a)⁻¹ • z ∈ Dilation.back Λ ⁻¹' W ↔ _
  rw [← inside ha,smul_inv_smul₀ (span_pos ha).ne']

theorem no_poles (ha : 0 < a) (w : WallData v H μ p₁ p₂ β i o U V D W Ψ C₁)
    (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol) :
    Cuts.Gauss (vessel a Λ W) (a^2*10) Gyro.epsVac 0 (magnetic a r) := by
  have p := span_pos ha
  have op := (background w Λ).isOpen
  refine ⟨Gyro.eps_pos,fun _ _ => ⟨measurable_const,0,ae_of_all _ (by simp)⟩,?_,?_⟩
  · intro t ht
    have e := pull_magnetic ha w.wall.op r (backward ha ht)
    rw [mul_div_cancel₀ _ (show a^2 ≠ 0 by positivity)] at e
    apply LocallyIntegrableOn.congr e
    rw [← pull_domain ha]
    exact (local_pull p op (magnetic_integrable r w (t/a^2))).smul (magneticUnit ε/a^2)
  intro t ht f cf kf hf
  have g := backward ha ht
  have j := fields_at ha r g
  rw [mul_div_cancel₀ _ (show a^2 ≠ 0 by positivity)] at j
  let b := fun z : Space => span a • z
  have cb : ContDiff ℝ ∞ b := by unfold b; fun_prop
  have sub : tsupport (f ∘ b) ⊆ Dilation.back Λ ⁻¹' W := by
    intro z hz
    exact (inside ha z).mp (hf (tsupport_comp_subset_preimage f cb.continuous hz))
  have l := model_zero r w g (cf.comp cb) (kf.comp_smul p.ne') sub
  have z : testFlux f (magnetic a r) t =
      (span a)^3 * ((magneticUnit ε/a^2/span a) *
        ∫ y, fderiv ℝ (f ∘ b) y (basisB r (t/a^2) y)) := by
    rw [testFlux,dilation p]
    congr 1
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [j] with z hz
    simp only [Function.comp_def,b]
    rw [fderiv_comp_smul,smul_apply,smul_eq_mul]
    by_cases u : z ∈ Dilation.back Λ ⁻¹' W
    · rw [(hz u).2,map_smul,smul_eq_mul]
      field_simp
    have not := mt (@hf (span a • z)) (mt (inside ha z).mp u)
    rw [fderiv_of_notMem_tsupport ℝ not]
    simp
  simp [z,l,testMass]

end DiluteMaxwell
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

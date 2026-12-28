/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionEstimate

/-! # A fixed cut for every time in a prescribed countable observation schedule -/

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

variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)
variable {h M : ℝ} {T : Set ℝ}

theorem cuts_integrable (he : 0 < ε) (pl : 0 < Λ) :
    ∀ᵐ η, Integrable (fun p : ℝ × Cone.Tangent => flow r p.1 (slice (p.2,η)))
      ((volume.restrict (Ioc (0:ℝ) 10)).prod volume) := by
  let m := volume.restrict (Ioc (0:ℝ) 10)
  have i := flow_space_time r he pl (by simp : (0:ℝ) ∈ Icc 0 10) (by simp : (10:ℝ) ∈ Icc 0 10)
  exact ((((MeasurePreserving.id m).prod slice_preserving).comp
    (measurePreserving_prodAssoc m volume volume)).integrable_comp_of_integrable i).prod_left_ae

/-- All sections of both densities are genuine integrals at the scheduled
times. The particle density is also integrable over the entire time-plane
product, independently of which readings were scheduled. -/
structure GoodCut (T : Set ℝ) (η : ℝ) : Prop where
  density : Integrable (fun p : ℝ × Cone.Tangent => flow r p.1 (slice (p.2,η)))
    ((volume.restrict (Ioc (0:ℝ) 10)).prod volume)
  current : IntervalIntegrable (fun a => amperes r a η) volume 0 10
  regular : AbsolutelyContinuousOnInterval (charge r η) 0 10
  derivative : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 10),
    HasDerivAt (charge r η) (-amperes r t η) t
  evolution : ∀ t ∈ Icc (0:ℝ) 10, ∀ u ∈ Icc (0:ℝ) 10,
    (∫ a in t..u, amperes r a η) = charge r η t - charge r η u
  readings : ∀ t ∈ T,
    Integrable (fun q => flow r t (slice (q,η))) ∧
    Integrable (fun q => normalD r t (slice (q,η))) ∧
    charge r η t = coulombs r t η

theorem good_cuts (w : WallData v H μ p₁ p₂ β i o U V D W Ψ C₁)
    (he : 0 < ε) (ready : Ready v W h Λ)
    (ct : T.Countable) (sub : T ⊆ Icc (0:ℝ) 10) :
    ∀ᵐ η ∂volume.restrict (band h (SI.light*Λ)), GoodCut r T η := by
  have e : ∀ᵐ η ∂volume.restrict (band h (SI.light*Λ)), ∀ t ∈ T,
      Integrable (fun q => flow r t (slice (q,η))) ∧
      Integrable (fun q => normalD r t (slice (q,η))) ∧
      charge r η t = coulombs r t η := by
    apply (ae_ball_iff ct).mpr
    intro t ht
    filter_upwards [ae_restrict_of_ae (slice_int (flow_slice r he ready.1 (sub ht)).1).prod_left_ae,
      ae_restrict_of_ae (slice_int (normalD_int r w ready.1 (sub ht))).prod_left_ae,
      charge_eq_flux r w he ready (sub ht)] with η i j eq
    exact ⟨i,j,eq⟩
  filter_upwards [ae_restrict_of_ae (cuts_integrable r he ready.1),
    ae_restrict_of_ae (charge_dynamics r he ready.1),e] with η p k a
  exact ⟨p,k.1,k.2.1,k.2.2.1,k.2.2.2,a⟩

theorem band_length {d : ℝ} (pd : 0 < d) (ph : 0 < h) :
    volume.real (band h d) = 2*d*h := by
  rw [band,Real.volume_real_Ioo,max_eq_left (by linarith [mul_pos pd ph])]
  ring

/-- A single fixed section for all scheduled readings, with a bound on
the total absolute conduction through that section over the whole pulse.
In particular the same bound controls the magnitude of the displacement
flux at every scheduled time and the representative at all other times. -/
theorem fixed_cut_with (w : WallData v H μ p₁ p₂ β i o U V D W Ψ C₁)
    (he : 0 < ε) (ph : 0 < h) (ready : Ready v W h Λ) (cb : CollarBound v M Λ)
    (ct : T.Countable) (sub : T ⊆ Icc (0:ℝ) 10)
    {G : ℝ → Prop} (g : ∀ᵐ η ∂volume.restrict (band h (SI.light*Λ)), G η) :
    ∃ η ∈ band h (SI.light*Λ), GoodCut r T η ∧ G η ∧
      throughput r η ≤ (5 * cap ε P N L * M / h) * (SI.light*Λ) := by
  let S := band h (SI.light*Λ)
  have pd := mul_pos light_pos ready.1
  have pos : 0 < volume.real S := by
    rw [band_length pd ph]
    positivity
  have ne : volume.restrict S ≠ 0 := by
    rw [← measureReal_restrict_apply_univ S] at pos
    intro z
    rw [z] at pos
    simp at pos
  have a : ∀ᵐ η ∂volume.restrict S, η ∈ S ∧ GoodCut r T η ∧ G η :=
    (ae_restrict_mem (show MeasurableSet S from measurableSet_Ioo)).and
      ((good_cuts r w he ready ct sub).and g)
  have : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  obtain ⟨i,b⟩ := throughput_bound r he ready.1 cb
  obtain ⟨η,g,k⟩ := exists_notMem_null_le_average ne i.restrict (ae_iff.mp a)
  obtain ⟨mem,good,gη⟩ := not_not.mp (show ¬¬(η ∈ S ∧ GoodCut r T η ∧ G η) from g)
  refine ⟨η,mem,good,gη,k.trans ?_⟩
  rw [setAverage_eq,smul_eq_mul,band_length pd ph]
  refine (mul_le_mul_of_nonneg_left
    ((setIntegral_le_integral i (ae_of_all _ (throughput_nonneg r)) (s:=S)).trans b)
    (inv_nonneg.mpr (by positivity))).trans_eq ?_
  field_simp [light_pos.ne']
  ring

theorem fixed_cut (w : WallData v H μ p₁ p₂ β i o U V D W Ψ C₁)
    (he : 0 < ε) (ph : 0 < h) (ready : Ready v W h Λ) (cb : CollarBound v M Λ)
    (ct : T.Countable) (sub : T ⊆ Icc (0:ℝ) 10) :
    ∃ η ∈ band h (SI.light*Λ), GoodCut r T η ∧
      throughput r η ≤ (5 * cap ε P N L * M / h) * (SI.light*Λ) := by
  simpa using fixed_cut_with r w he ph ready cb ct sub (G:=fun _ => True) (by simp)


end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

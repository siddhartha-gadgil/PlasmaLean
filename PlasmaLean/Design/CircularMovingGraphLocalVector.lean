/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphLocalRecover

/-! # Vector recovery from localized Green data -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
variable {B V : Space → Space} {U : Set Space}

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (D : X →ₗ[ℝ] (Space → Space)) {L : Set Space}

open PhaseData Frequency CoilControl.SmoothBoundary

open CoilControl

open Fields.QSRank AmbientShift
open scoped ShapeCoefficient

open CoilControl.Newtonian Newtonian.Smooth

variable {Ψ : Space ≃ₜ Space} {K : Set Space}
variable {S Ω : Set Space} {Y : Space → Space}

def Recovered (U S : Set Space) (Y : Space → Space) :=
  ∃ W : Space → Space, ContDiff ℝ 2 W ∧ ∀ᵐ x ∂volume.restrict U, x ∈ S → W x = Y x

theorem recover_vector (cp : IsCompact S) (op : IsOpen Ω) (inc : S ⊆ Ω)
    (mu : MeasurableSet U) (l : IntegrableOn Y (U ∩ Ω))
    (load : ∀ e : Space, ∃ b : Space → ℝ, ContDiff ℝ 4 b ∧ HasCompactSupport b ∧
      (∀ x ∈ frontier U, fieldDiv (gradient b) x = 0 ∧
        fderiv ℝ (fieldDiv (gradient b)) x = 0 ∧
        fderiv ℝ (fderiv ℝ (fieldDiv (gradient b))) x = 0) ∧
      ∀ φ : Space → ℝ, ContDiff ℝ 3 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ x in U, ⟪e,Y x⟫ * fieldDiv (gradient φ) x) =
        (∫ x in U, b x * fieldDiv (gradient φ) x) -
        (∫ x in U, φ x * fieldDiv (gradient b) x)) : Recovered U S Y := by
  have coord (j : Fin 3) : ∃ W : Space → ℝ, ContDiff ℝ 2 W ∧
      ∀ᵐ x ∂volume.restrict U, x ∈ S → W x = Y x j := by
    obtain ⟨b,c,k,z,e⟩ := load (EuclideanSpace.single j 1)
    have m : Integrable (U.indicator (Ω.indicator (fun x => Y x j))) volume := by
      rw [show U.indicator (Ω.indicator (fun x => Y x j)) =
          (U ∩ Ω).indicator (fun x => Y x j) by
        ext x
        by_cases a : x ∈ U <;> by_cases b : x ∈ Ω <;> simp [a,b] ]
      exact (integrable_indicator_iff (mu.inter op.measurableSet)).mpr
        ((EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp l)
    obtain ⟨d,kd⟩ := zero_extend_two c k z
    exact recover_local_two cp op inc mu m.locallyIntegrable (c.of_le (by norm_num)) k d kd (by simpa using e)
  choose W c e using coord
  refine ⟨fun x => WithLp.toLp 2 (fun j => W j x),(contDiff_piLp 2).mpr c,?_⟩
  filter_upwards [ae_all_iff.mpr e] with x hx
  intro hs
  ext j
  exact hx j hs

theorem window_pair {Z : Space → Space} (op : IsOpen Ω)
    (l : IntegrableOn Y (U ∩ Ω)) (c : Continuous Z) (k : HasCompactSupport Z)
    (s : tsupport Z ⊆ Ω) :
    IntegrableOn (fun x => ⟪Z x,Y x⟫) U := by
  have i : Integrable (Ω.indicator Y) (volume.restrict U) := by
    rw [integrable_indicator_iff op.measurableSet,IntegrableOn,
      Measure.restrict_restrict op.measurableSet,inter_comm]
    exact l
  obtain ⟨C,b⟩ := k.exists_bound_of_continuous c
  have e : (fun x => ⟪Z x,Y x⟫) = fun x => ⟪Z x,Ω.indicator Y x⟫ := by
    funext x
    by_cases m : x ∈ Ω
    · rw [indicator_of_mem m]
    rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport Z from fun h => m (s h))]
    simp
  rw [e]
  apply (i.norm.const_mul C).mono' (c.aestronglyMeasurable.inner i.aestronglyMeasurable)
  filter_upwards with x
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (b x) (norm_nonneg _))

theorem local_split (op : IsOpen Ω) (l : IntegrableOn Y (U ∩ Ω))
    (nf : NoFlux U K Y) (inc : Ω ⊆ K)
    (e : Space) {φ : Space → ℝ} (c : ContDiff ℝ 3 φ) (k : HasCompactSupport φ)
    (s : tsupport φ ⊆ Ω) :
    (ContDiff ℝ 2 (rotAlong e φ) ∧ HasCompactSupport (rotAlong e φ) ∧
      tsupport (rotAlong e φ) ⊆ K) ∧
    (∫ x in U, ⟪e,Y x⟫ * fieldDiv (gradient φ) x) =
      ∫ x in U, ⟪fieldCurl (rotAlong e φ) x,Y x⟫ := by
  let ψ := derivAlong e φ
  let Z := rotAlong e φ
  have dg : ContDiff ℝ 2 (gradient φ) :=
    (InnerProductSpace.toDual ℝ Space).symm.contDiff.comp (c.fderiv_right (by norm_num))
  have cp : ContDiff ℝ 2 ψ := dg.inner ℝ contDiff_const
  have cz : ContDiff ℝ 2 Z := (crossBilinear e).contDiff.comp dg
  have sp : tsupport ψ ⊆ tsupport φ :=
    grad_test_support fun _ h => by simp [ψ,derivAlong,h]
  have sz : tsupport Z ⊆ tsupport φ := grad_test_support fun x h => by
    change crossBilinear e (gradient φ x) = _
    rw [h,map_zero]
  have kp := k.of_isClosed_subset (isClosed_tsupport _) sp
  have kz := k.of_isClosed_subset (isClosed_tsupport _) sz
  refine ⟨⟨cz,kz,sz.trans (s.trans inc)⟩,?_⟩
  have sg : tsupport (gradient ψ) ⊆ tsupport ψ := grad_test_support (fun _ h => h)
  have gi := window_pair op l (gradient_test cp).1.continuous
    (kp.of_isClosed_subset (isClosed_tsupport _) sg) (sg.trans (sp.trans s))
  have cc : Continuous (fieldCurl Z) := by
    have da := cz.continuous_fderiv (by norm_num)
    unfold fieldCurl curlOp Z
    fun_prop
  have sc : tsupport (fieldCurl Z) ⊆ tsupport Z := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    contrapose hx
    simp only [Function.mem_support,not_ne_iff]
    have d := notMem_tsupport_iff_eventuallyEq.mp (show x ∉ tsupport Z from hx)
    simp [fieldCurl,d.fderiv_eq,Pi.zero_def,curlOp]
    ext i
    fin_cases i <;> rfl
  have a : (fun x => ⟪e,Y x⟫ * fieldDiv (gradient φ) x) =
      fun x => ⟪gradient ψ x,Y x⟫ + ⟪fieldCurl Z x,Y x⟫ := by
    funext x
    rw [mul_comm,← real_inner_smul_left,laplace_split c,inner_add_left]
    rfl
  have b : (fun x => ⟪gradient ψ x,Y x⟫) = fun x => ⟪Y x,gradient ψ x⟫ :=
    funext fun x => real_inner_comm _ _
  have kc := kz.of_isClosed_subset (isClosed_tsupport _) sc
  rw [a,integral_add gi (window_pair op l cc kc (sc.trans (sz.trans s))),b,
    nf ψ cp kp (sp.trans (s.trans inc)),zero_add]

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

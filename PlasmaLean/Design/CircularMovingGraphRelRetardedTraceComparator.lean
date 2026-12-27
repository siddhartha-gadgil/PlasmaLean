/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTracePath

/-! # Renormalizing mild L¹ solutions along characteristics -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

variable {φ : Weight}

namespace Test

theorem compact_run (r : Test φ) (m q : Fin 6 → ℝ) (pm : ∀ i, 0 < m i)
    (D H : Flight.Field) :
    ∃ K : Set Phase, IsCompact K ∧ ∀ s z, z ∉ K → eval φ s (run m q pm D H 0 s z) = 0 := by
  let A := fun i : Fin 6 => fun z : ℝ × Point => run m q pm D H z.1 0 (z.2.1,i,z.2.2)
  have ca (i) : Continuous (A i) :=
    (Species.joint m q pm D H).comp (show Continuous (fun z : ℝ × Point =>
      (z.1,(0:ℝ),z.2.1,i,z.2.2)) by fun_prop)
  refine ⟨⋃ i, A i '' tsupport (φ i),
    isCompact_iUnion (fun i => (r.supp i).isCompact.image (ca i)),?_⟩
  intro s z h
  let y := run m q pm D H 0 s z
  by_contra g
  apply h
  apply mem_iUnion.mpr
  refine ⟨y.2.1,(s,y.1,y.2.2),subset_tsupport (φ y.2.1) g,?_⟩
  simp [A,y,run,Driver.compose,Driver.start]

theorem eval_int (r : Test φ) (t : ℝ) : Integrable (eval φ t) ν := by
  let A := fun i : Fin 6 => fun z : ℝ × Point => (z.2.1,i,z.2.2)
  have ca (i) : Continuous (A i) := by unfold A; fun_prop
  have k : IsCompact (⋃ i, A i '' tsupport (φ i)) :=
    isCompact_iUnion fun i => (r.supp i).isCompact.image (ca i)
  refine (r.eval_cont t).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact k ?_)
  intro z hz
  exact mem_iUnion.mpr ⟨z.2.1,(t,z.1,z.2.2),subset_tsupport _ hz,rfl⟩

def density (r : Test φ) (t : ℝ) : Total := (r.eval_int t).toL1 _

theorem density_ae (r : Test φ) (t : ℝ) :
    r.density t =ᵐ[ν] eval φ t := (r.eval_int t).coeFn_toL1

end Test

variable (m q : Fin 6 → ℝ) (pm : ∀ i, 0 < m i) (D H : Flight.Field)

theorem comparator_path (c : ∀ i, ContDiff ℝ 1 (φ i)) (k : ∀ i, HasCompactSupport (φ i))
    (t : ℝ) :
    let v : Test φ := ⟨fun i => (c i).continuous,k⟩
    let j := stream_test m q D H c k pm
    HasDerivAt (fun s => transport m q pm D H 1 s 0 (v.density s))
      (transport m q pm D H 1 t 0 (j.density t)) t := by
  intro v j
  let F := fun s z => eval φ s (run m q pm D H 0 s z)
  let G := fun s z => eval (stream m q D H φ) s (run m q pm D H 0 s z)
  have g (s z) : HasDerivAt (fun u => F u z) (G s z) s := by
    let d := lorentz (q z.2.1) D H (pm z.2.1)
    exact ((c z.2.1).differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id' s).prodMk (d.ode 0 s (z.1,z.2.2)))
  have ae {ψ : Weight} (v : Test ψ) (s) :
      transport m q pm D H 1 s 0 (v.density s) =ᵐ[ν] (fun z => eval ψ s (run m q pm D H 0 s z)) :=
    (transport_ae m q pm D H 1 s 0 _).trans
      ((Species.preserves m q pm D H 0 s).quasiMeasurePreserving.ae (v.density_ae s))
  obtain ⟨K,cp,bd⟩ := j.compact_run m q pm D H
  obtain ⟨B,b⟩ := j.bound
  have w : IntegrableOn (fun _ => B) K ν := integrableOn_const cp.measure_lt_top.ne
  refine l1_curve_deriv (F:=F) (ae v) (fun s =>
    (v.eval_cont s).measurable.comp (Species.preserves m q pm D H 0 s).measurable)
    ?_ (w.integrable_indicator cp.measurableSet) ?_
  · filter_upwards [ae j t] with z e
    rw [e]
    exact g t z
  filter_upwards [self_mem_nhdsWithin] with s hs
  have ns : ‖s-t‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hs)
  filter_upwards with z
  have bound (a : ℝ) (_ : a ∈ (univ : Set ℝ)) : ‖G a z‖ ≤ K.indicator (fun _ => B) z := by
    by_cases h : z ∈ K
    · rw [indicator_of_mem h]
      simpa only [Complex.norm_real] using b a (run m q pm D H 0 a z)
    rw [indicator_of_notMem h,show G a z = 0 from bd a z h,norm_zero]
  have l := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun a _ => (g a z).hasDerivWithinAt) bound convex_univ (mem_univ t) (mem_univ s)
  rw [slope_def_module,norm_smul,norm_inv,inv_mul_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) ns.symm),
    mul_comm]
  exact l

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

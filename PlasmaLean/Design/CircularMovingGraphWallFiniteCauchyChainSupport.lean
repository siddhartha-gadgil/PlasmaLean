/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyChainBound

/-! # Smooth coefficients of fixed compact spatial support -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff

variable {Ω ι : Type} [Fintype ι] {u v : Ω → Profile ι}
variable {A : Coeff ι} {ν : ι → (ι → ℝ) → ℝ}

namespace Chain

variable {K : Set Space} {F : Space × (ι → ℝ) → ℝ}

/-- State derivatives may grow at infinity in state space. Only the
spatial support is required to be uniform. -/
structure Coefficient (K : Set Space) (F : Space × (ι → ℝ) → ℝ) : Prop where
  compact : IsCompact K
  smooth : ContDiff ℝ ∞ F
  outside : ∀ x ∉ K, ∀ z, F (x,z) = 0

def along (F : Space × (ι → ℝ) → ℝ) (u : Ω → Profile ι) :=
  fun o x => F (x,u o x)

def directional (F : Space × (ι → ℝ) → ℝ) (v : Space × (ι → ℝ)) :=
  fun z => fderiv ℝ F z v

theorem Coefficient.direction (a : Coefficient K F) (v : Space × (ι → ℝ)) :
    Coefficient K (directional F v) := by
  refine ⟨a.compact,(a.smooth.fderiv_right (by simp)).clm_apply contDiff_const,?_⟩
  intro x hx z
  have e : F =ᶠ[𝓝 (x,z)] fun _ => 0 := by
    filter_upwards [continuous_fst.continuousAt.eventually
      (a.compact.isClosed.isOpen_compl.mem_nhds hx)] with p hp
    exact a.outside p.1 hp p.2
  simp [directional,e.fderiv_eq]

theorem Coefficient.sup (a : Coefficient K F) (h : ∀ i, Sup (fun o x => u o x i)) :
    Sup (along F u) := by
  obtain ⟨B,_,b⟩ := state_bound h
  obtain ⟨C,c⟩ := (a.compact.prod (isCompact_closedBall (0 : ι → ℝ) B)).exists_bound_of_continuousOn
    a.smooth.continuous.continuousOn
  refine ⟨fun o => a.smooth.comp (contDiff_id.prodMk (sup_smooth h o)),
    max 0 C,le_max_left _ _,?_⟩
  intro o x
  by_cases k : x ∈ K
  · rw [← Real.norm_eq_abs]
    exact (c _ (mk_mem_prod k (state_mem (b o x)))).trans (le_max_right _ _)
  · rw [along,a.outside x k,abs_zero]
    exact le_max_left _ _

theorem Coefficient.square (a : Coefficient K F) (h : ∀ i, Sup (fun o x => u o x i)) :
    Square (along F u) := by
  obtain ⟨s,C,p,c⟩ := a.sup h
  have hc (o : Ω) : HasCompactSupport (along F u o) :=
    HasCompactSupport.of_support_subset_isCompact a.compact
      (fun x hx => by_contra fun n => hx (a.outside x n _))
  refine ⟨s,hc,volume.real K * C^2,by positivity,?_⟩
  intro o
  have w : mass (along F u o) = ∫ x in K, along F u o x ^ 2 := by
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [along,a.outside x hx]; norm_num)
  have i : IntegrableOn (fun _ : Space => C^2) K volume :=
    integrableOn_const a.compact.measure_lt_top.ne
  rw [w,← smul_eq_mul,← setIntegral_const]
  exact setIntegral_mono_on (mass_int (s o).continuous (hc o)).integrableOn i
    a.compact.measurableSet fun x _ => (sq_abs _).symm.trans_le
      (pow_le_pow_left₀ (abs_nonneg _) (c o x) 2)

end Chain

end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

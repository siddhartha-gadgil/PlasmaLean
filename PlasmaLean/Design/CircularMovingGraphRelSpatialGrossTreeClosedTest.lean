/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeProduct

/-! # Smooth bounded gates determine Borel measures on phase pairs -/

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
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

variable {W D : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {μ ν : Measure Code} {P : Measure Stack} {u : Code} {H : Stack}
variable {n : ℕ}
variable {N : ℕ → FiniteMeasure Code} {Q : FiniteMeasure Code}
    {a : Schedule} {L : Filter ℕ}
variable {R : Measure (Tree.Path D)}
variable {U : Set (Space × Mark)} {φ ψ : Space → ℝ}

abbrev PairSpace := Space × Space

def pairRead (φ ψ : Space → ℝ) (z : PairSpace) := φ z.1 * ψ z.2

theorem closed_tests {A : Set Space} (p : IsClosed A) :
    ∃ f : ℕ → Space → ℝ, (∀ n, GateTest (f n)) ∧
      ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (A.indicator (1 : Space → ℝ) x)) := by
  obtain ⟨k,c,r,_,e⟩ := exists_contDiff_support_eq_eq_one_iff
    (n:=⊤) isOpen_univ p (subset_univ A)
  have m (x : Space) : k x ∈ Icc (0 : ℝ) 1 := r (mem_range_self x)
  refine ⟨fun n x => (k x)^n,fun n =>
    ⟨c.pow n,fun x => ⟨pow_nonneg (m x).1 _,pow_le_one₀ (m x).1 (m x).2⟩⟩,?_⟩
  intro x
  by_cases l : x ∈ A
  · rw [indicator_of_mem l]
    simp only [(e x).mp l,one_pow,Pi.one_apply]
    exact tendsto_const_nhds
  rw [indicator_of_notMem l]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (m x).1 ((m x).2.lt_of_ne (mt (e x).mpr l))

theorem pair_limit {A C : Set Space} {f g : ℕ → Space → ℝ}
    (l : ∀ n, GateTest (f n)) (r : ∀ n, GateTest (g n))
    (p : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (A.indicator (1 : Space → ℝ) x)))
    (q : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (C.indicator (1 : Space → ℝ) x)))
    (m : Measure PairSpace) [IsFiniteMeasure m] :
    Tendsto (fun n => ∫ z, pairRead (f n) (g n) z ∂m) atTop
      (𝓝 (∫ z, (A ×ˢ C).indicator (1 : PairSpace → ℝ) z ∂m)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ (integrable_const _) ?_ ?_
  · intro n
    exact ((((l n).smooth.continuous.comp continuous_fst).mul
      ((r n).smooth.continuous.comp continuous_snd))).aestronglyMeasurable
  · intro n
    filter_upwards with z
    have b : pairRead (f n) (g n) z ∈ Icc (0 : ℝ) 1 := readout_mem (l n) (r n) (z.1,0,z.2)
    rw [Real.norm_of_nonneg b.1]
    exact b.2
  filter_upwards with z
  have b := (p z.1).mul (q z.2)
  by_cases s : z.1 ∈ A <;> by_cases w : z.2 ∈ C <;>
    simpa [indicator,s,w,pairRead] using b

theorem pair_ext {m k : Measure PairSpace} [IsFiniteMeasure m] [IsFiniteMeasure k]
    (e : ∀ φ ψ, GateTest φ → GateTest ψ →
      (∫ z, pairRead φ ψ z ∂m) = ∫ z, pairRead φ ψ z ∂k) : m = k := by
  let C := {s : Set Space | IsClosed s}
  have r : IsCountablySpanning C := ⟨fun _ => univ,fun _ => isClosed_univ,by ext x; simp⟩
  have d : MeasurableSpace.generateFrom C = (inferInstance : MeasurableSpace Space) :=
    (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed).symm
  refine Measure.ext_of_generateFrom_of_iUnion _ (fun _ => univ)
    (generateFrom_eq_prod d d r r).symm (isPiSystem_isClosed.prod isPiSystem_isClosed)
    (by ext x; simp) (fun _ => ⟨univ,isClosed_univ,univ,isClosed_univ,by simp⟩)
    (fun _ => measure_ne_top _ _) ?_
  rintro _ ⟨A,a,B,b,rfl⟩
  obtain ⟨f,l,p⟩ := closed_tests a
  obtain ⟨g,w,q⟩ := closed_tests b
  have j := tendsto_nhds_unique (pair_limit l w p q m)
    ((pair_limit l w p q k).congr' (Eventually.of_forall fun n => (e _ _ (l n) (w n)).symm))
  have z := (show IsClosed A from a).measurableSet.prod (show IsClosed B from b).measurableSet
  rw [integral_indicator_one z,integral_indicator_one z] at j
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp j


end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitNarrow

/-! # Local limits of the signed and commonly activated reaction sources -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

namespace Local

namespace Reaction

open Flight.Species
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {σ : Measure X}
    {a b : ℕ → X → ℝ} {f g : X → ℝ}

namespace StrongScalar

/-- A fixed scalar is a bounded convergent observation on every finite region. -/
theorem constant [IsFiniteMeasure σ] (C : ℝ) :
    StrongScalar σ (fun _ _ => C) (fun _ => C) := by
  refine ⟨fun _ => integrable_const _,integrable_const _,
    ⟨‖C‖,norm_nonneg _,fun _ => ae_of_all _ fun _ => le_rfl,
      ae_of_all _ fun _ => le_rfl⟩,?_⟩
  simpa only [normOne,Pi.sub_apply,sub_self,norm_zero,integral_zero] using
    (tendsto_const_nhds (x := (0:ℝ)) (f := atTop (α := ℕ)))

/-- Addition preserves bounded strong convergence. -/
theorem add (h : StrongScalar σ a f) (k : StrongScalar σ b g) :
    StrongScalar σ (fun n x => a n x + b n x) (fun x => f x + g x) := by
  obtain ⟨A,p,s,l⟩ := h.bound
  obtain ⟨B,q,v,m⟩ := k.bound
  refine ⟨fun n => (h.seq n).add (k.seq n),h.limit.add k.limit,
    ⟨A+B,add_nonneg p q,?_,?_⟩,?_⟩
  · intro n
    filter_upwards [s n,v n] with x y z
    exact (norm_add_le _ _).trans (add_le_add y z)
  · filter_upwards [l,m] with x y z
    exact (norm_add_le _ _).trans (add_le_add y z)
  have d := h.one.add k.one
  rw [add_zero] at d
  refine squeeze_zero' (Eventually.of_forall fun _ =>
    integral_nonneg fun _ => norm_nonneg _) ?_ d
  filter_upwards with n
  have i := ((h.seq n).add (k.seq n)).sub (h.limit.add k.limit)
  have u := ((h.seq n).sub h.limit).norm
  have w := ((k.seq n).sub k.limit).norm
  unfold normOne
  rw [← integral_add u w]
  refine integral_mono i.norm (u.add w) ?_
  intro x
  simp only [Pi.sub_apply]
  rw [show a n x + b n x - (f x + g x) = (a n x - f x) + (b n x - g x) by ring]
  exact norm_add_le _ _

/-- Subtraction of the two removed populations also preserves the limit. -/
theorem sub [IsFiniteMeasure σ] (h : StrongScalar σ a f) (k : StrongScalar σ b g) :
    StrongScalar σ (fun n x => a n x - b n x) (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg,neg_one_mul] using h.add ((constant (-1)).mul k)

end StrongScalar

variable {p : ℝ≥0∞} {P : Parameters} {R : ℝ}
    {U : ℕ → X → Fiber p} {u : X → Fiber p}
    {φ : Fin 6 → Space → ℝ}

/-- The signed source paired with a six-species laboratory test. -/
def tested (P : Parameters) (φ : Fin 6 → Space → ℝ) (u : Fiber p) :=
  ∫ y, net P u y * φ y.1 y.2 ∂Flight.Species.μ

/-- Species decomposition without a distributional convergence assumption
on the individual momenta. -/
theorem tested_eq (P : Parameters) (u : Fiber p) (c : ∀ i, Continuous (φ i)) :
    tested P φ u = ((∫ y, density P alpha u y * φ 4 y) +
      (∫ y, density P neutron u y * φ 5 y)) -
      ((∫ y, density P takeD u y * φ 0 y) + (∫ y, density P takeT u y * φ 1 y)) := by
  rw [tested,integral_prod _ (net_integrable P u c),integral_count]
  simp [Fin.sum_univ_succ,integral_neg,fun x => (net_slots P u x).1,
    fun x => (net_slots P u x).2.1,fun x => (net_slots P u x).2.2.1,
    fun x => (net_slots P u x).2.2.2.1,fun x => (net_slots P u x).2.2.2.2.1,
    fun x => (net_slots P u x).2.2.2.2.2]
  ring

/-- Strong convergence of the complete signed test on a finite base region. -/
theorem FuelLimit.test [IsFiniteMeasure σ] (h : FuelLimit σ R P U u)
    (c : ∀ i, Continuous (φ i)) :
    StrongScalar σ (fun n x => tested P φ (U n x)) (fun x => tested P φ (u x)) := by
  simp_rw [fun v => tested_eq P v c]
  exact ((h.outlet outlet_alpha (c 4)).add (h.outlet outlet_neutron (c 5))).sub
    ((h.outlet outlet_D (c 0)).add (h.outlet outlet_T (c 1)))

/-- Pointwise counterpart at any cell where all continuous averages converge. -/
theorem Narrow.test {v : ℕ → Fiber p} {w : Fiber p} (h : Narrow P R v w)
    (c : ∀ i, Continuous (φ i)) :
    Tendsto (fun n => tested P φ (v n)) atTop (𝓝 (tested P φ w)) :=
  (h.single.test c).pointwise

variable [Fact (1 ≤ p)] (hp : p = 1 ∨ p = 2) (θ : Activation p)

/-- No common exceptional set of momentum representatives is needed to
factor out the scalar activation in a weak moment. -/
theorem tested_activated (P : Parameters) (φ : Fin 6 → Space → ℝ) (t : ℝ) (v : Fiber p) :
    (∫ y, activated P hp θ t v y * φ y.1 y.2 ∂Flight.Species.μ) =
      θ.value t v * tested P φ v := by
  rw [tested,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [activated_ae P hp θ t v] with y e
  rw [e,mul_assoc]

/-- The common activation can depend on local non-fuel moments and on time.
It enters the limiting tested source exactly once. -/
theorem FuelLimit.activated_test [IsFiniteMeasure σ] (h : FuelLimit σ R P U u)
    (c : ∀ i, Continuous (φ i)) (t : X → ℝ)
    (j : StrongScalar σ (fun n x => θ.value (t x) (U n x)) (fun x => θ.value (t x) (u x))) :
    StrongScalar σ
      (fun n x => ∫ y, activated P hp θ (t x) (U n x) y * φ y.1 y.2 ∂Flight.Species.μ)
      (fun x => ∫ y, activated P hp θ (t x) (u x) y * φ y.1 y.2 ∂Flight.Species.μ) := by
  simp_rw [tested_activated]
  exact j.mul (h.test c)

/-- The same weak test at an individual physical cell. -/
theorem Narrow.activated_test {v : ℕ → Fiber p} {w : Fiber p} (h : Narrow P R v w)
    (c : ∀ i, Continuous (φ i)) (t : ℝ)
    (j : Tendsto (fun n => θ.value t (v n)) atTop (𝓝 (θ.value t w))) :
    Tendsto (fun n => ∫ y, activated P hp θ t (v n) y * φ y.1 y.2 ∂Flight.Species.μ)
      atTop (𝓝 (∫ y, activated P hp θ t w y * φ y.1 y.2 ∂Flight.Species.μ)) := by
  simp_rw [tested_activated]
  exact j.mul (h.test c)

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

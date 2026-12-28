/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinVisits

/-! # Borel adjacency and matching consecutive endpoints -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Gross.Join
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ProbabilityTheory

variable {Z Y : Type} [MeasurableSpace Z] [MeasurableSpace Y]
    {α β χ σ ν : Measure Z} {μ : Measure Y} {s e : Y → Z}
variable {K : Kernel Z (Y × Bool)}
variable {y₀ : Y}
variable {P : Measure (Trail Z Y)}

/-- The point after the first n segments, for n within the history. -/
def anchor (e : Y → Z) (h : Trail Z Y) : ℕ → Z
  | 0 => origin h
  | n+1 => e (entry h n)

def Linked (s e : Y → Z) (h : Trail Z Y) :=
  (∀ n, n < length h → s (entry h n) = anchor e h n) ∧
    ∀ n, n = length h → h.1 = anchor e h n

theorem anchor_meas (m : Measurable e) (n : ℕ) :
    Measurable (fun h => anchor e h n) := by
  cases n with
  | zero => exact origin_meas
  | succ n => exact m.comp (entry_meas n)

theorem linked_meas [MeasurableEq Z] (a : Measurable s) (b : Measurable e) :
    MeasurableSet {h | Linked s e h} := by
  change MeasurableSet ({h | ∀ n, n < length h → s (entry h n) = anchor e h n} ∩
    {h | ∀ n, n = length h → h.1 = anchor e h n})
  apply MeasurableSet.inter
  · rw [ofPred_forall]
    exact MeasurableSet.iInter fun n => (available_meas n).imp
      (measurableSet_eq_fun (a.comp (entry_meas n)) (anchor_meas b n))
  · rw [ofPred_forall]
    exact MeasurableSet.iInter fun n => (measurableSet_eq_fun measurable_const length_meas).imp
      (measurableSet_eq_fun measurable_fst (anchor_meas b n))

omit [MeasurableSpace Z] [MeasurableSpace Y] in
theorem anchor_old (e : Y → Z) (q : Trial Z Y) {n : ℕ} (l : n ≤ length q.1) :
    anchor e (extend e q) n = anchor e q.1 n := by
  cases n with
  | zero => rfl
  | succ n => exact congrArg e (entry_old _ _ l)

omit [MeasurableSpace Z] [MeasurableSpace Y] in
theorem Linked.extend {q : Trial Z Y} (a : Linked s e q.1) (b : s q.2.1 = q.1.1) :
    Linked s e (Join.extend e q) := by
  constructor
  · intro n h
    have l := Nat.lt_succ_iff.mp (show n < length q.1 + 1 from h)
    rw [anchor_old e q l]
    rcases l.lt_or_eq with j|j
    · rw [entry_old e q j]
      exact a.1 n j
    rw [j,entry_new,b]
    exact a.2 _ rfl
  intro n h
  rw [show n = length q.1 + 1 from h,anchor,entry_new]
  rfl

theorem Process.linked [MeasurableEq Z] [IsMarkovKernel K]
    (p : Process μ s e α β χ y₀ K P) : ∀ᵐ h ∂done e K P, Linked s e h := by
  refine p.invariant (linked_meas p.start p.finish) ?_ ?_
  · intro z
    exact ⟨fun n h => False.elim (Nat.not_lt_zero n h),fun n h =>
      (by rw [show n = 0 from h]; rfl)⟩
  filter_upwards [p.link] with q h
  exact fun k => Linked.extend k h

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Gross.Join

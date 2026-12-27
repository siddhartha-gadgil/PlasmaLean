/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelTransferTerm
public import PlasmaLean.Design.CircularMovingGraphRelMildTerm

/-! # Compact, matched losses and reset gains on a momentum fiber -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Transfer
open Fields Set MeasureTheory Filter Topology Metric Mild Flight.Species RelFiber
open Kernel.Local.Reaction (place place_meas place_integral)
open scoped ENNReal NNReal



structure Window where
  χ : Space → ℝ
  meas : Measurable χ
  input : ∀ x, χ x ∈ Icc 0 1
  W : ℝ
  cut : ∀ x ∉ closedBall 0 W, χ x = 0
  M : ℝ
  mp : 0 ≤ M

namespace Window
variable (w : Window) {m cap : ℝ} (h : Profile m cap)

def ceiling : ℝ := (h.window.compact.exists_bound_of_continuous h.window.smooth.continuous).choose

theorem major (x : Space) : h.density x ≤ ceiling h :=
  (le_abs_self _).trans
    ((h.window.compact.exists_bound_of_continuous h.window.smooth.continuous).choose_spec x)

def reset (i j : Fin 6) : Block where
  src := i
  dst := j
  χ := w.χ
  h := h.density
  meas := w.meas
  target := h.window.smooth.continuous.measurable
  W := max w.W (m + cap)
  H := ceiling h
  hp := (h.window.nonneg 0).trans (major h _)
  input := w.input
  output x := ⟨h.window.nonneg x,major h x⟩
  cut x hx := w.cut x (fun e => hx (closedBall_subset_closedBall (le_max_left _ _) e))
  reach x hx := by
    rw [mem_closedBall_zero_iff,not_le] at hx
    apply h.window.cutoff
    have b : ‖x‖ ≤ √(m^2+‖x‖^2) :=
      (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (le_add_of_nonneg_left (sq_nonneg _))
    change cap ≤ √(m^2+‖x‖^2) - m
    linarith [le_max_right w.W (m+cap)]
  unit := h.unit
  M := w.M
  mp := w.mp

def alpha (b : Calibrated) : Block := w.reset b.ash 4 3
def cold (b : Calibrated) : Block := w.reset b.low 2 2
def hot (b : Calibrated) : Block := w.reset b.high 2 2

variable {p : ℝ≥0∞}

/-- One and the same accepted population enters both the source and sink. -/
def number (i : Fin 6) (u : Fiber p) := ∫ x, w.χ x * clip w.M u (i,x)

theorem reset_count (i j : Fin 6) (u : Fiber p) :
    (w.reset h i j).count u = w.number i u := by
  unfold Block.count number
  rw [← place_integral i]
  apply integral_congr_ae
  filter_upwards with y
  change place i w.χ y * clip w.M u y = _
  unfold place
  by_cases e : y.1 = i
  · rcases y with ⟨l,x⟩
    simp only at e
    subst l
    simp
  simp [e]

theorem shared (b : Calibrated) (u : Fiber p) :
    (w.hot b).count u = (w.cold b).count u := rfl

variable [Fact (1 ≤ p)]

theorem reset_eq (i j : Fin 6) (r : Rate (w.reset h i j) p) (t : ℝ) {u : Fiber p}
    (b : Box w.M u) :
    ∀ᵐ y ∂μ, r.gain t u y = (r.max:ℝ)*u y +
      r.val t u * (w.number i u * place j h.density y - place i w.χ y * u y) := by
  filter_upwards [r.gain_ae t u] with y e
  rw [e,reset_count]
  change _ + _ * (_ - place i w.χ y * clip w.M u y) = _
  rw [b.fix]
  rfl

variable (b : Calibrated) (q : ℝ)

def alphaTerm (r : Rate (w.alpha b) 1) :
    SourceTerm (charges q) r.max (r.J * ceiling b.ash) (w.alpha b).W r.gain :=
  r.term _ rfl (by change (4 : Fin 6) ∉ fuels; simp [fuels])
    (by change (3 : Fin 6) ∉ fuels; simp [fuels])

def coldTerm (r : Rate (w.cold b) 1) :
    SourceTerm (charges q) r.max (r.J * ceiling b.low) (w.cold b).W r.gain :=
  r.term _ rfl (by change (2 : Fin 6) ∉ fuels; simp [fuels])
    (by change (2 : Fin 6) ∉ fuels; simp [fuels])

def hotTerm (r : Rate (w.hot b) 1) :
    SourceTerm (charges q) r.max (r.J * ceiling b.high) (w.hot b).W r.gain :=
  r.term _ rfl (by change (2 : Fin 6) ∉ fuels; simp [fuels])
    (by change (2 : Fin 6) ∉ fuels; simp [fuels])

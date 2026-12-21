/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Circular.Selection

/-! # The response of each program equals the integral for its actual amplitudes -/
@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Control
open Set Filter Real Rotation MeasureTheory
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Actual controls enter linearly even when the two polarizations vary together. -/
theorem evaluate {θ : ℝ} {g : ℝ → ℝ → ℝ → E}
    (lin : ∀ a b t, g a b t = a • g 1 0 t + b • g 0 1 t)
    (reg : ∀ a b, ContinuousOn (g a b) (Icc (-θ) θ)) (p : Program) :
    Program.value θ g p =
      ∫ t in Icc (-θ) θ, g (p.amp false t) (p.amp true t) t := by
  have cont (q : Program) (i : Bool) : Continuous (fun t => q.amp i t) := by
    induction q with
    | zero => simp only [Program.amp]; fun_prop
    | atom => simp only [Program.amp]; fun_prop
    | plus _ _ hp hq => exact hp.add hq
    | scale _ _ hp => exact continuous_const.mul hp
  have ii (q : Program) : IntegrableOn (fun t => g (q.amp false t) (q.amp true t) t)
      (Icc (-θ) θ) volume := by
    simp_rw [fun t => lin (q.amp false t) (q.amp true t) t]
    exact (((cont q false).continuousOn.smul (reg 1 0)).add
      ((cont q true).continuousOn.smul (reg 0 1))).integrableOn_compact isCompact_Icc
  induction p with
  | zero => simp [Program.value,Program.amp,lin 0 0]
  | atom A B s n =>
    apply integral_congr_ae
    filter_upwards with t
    simp only [Program.amp, Bool.false_eq_true, ↓reduceIte]
    rw [lin A B, lin (A * _) (B * _), smul_add,smul_smul,smul_smul]
    rw [mul_comm _ A,mul_comm _ B]
  | plus p q hp hq =>
    rw [Program.value,hp,hq,← integral_add (ii p) (ii q)]
    apply integral_congr_ae
    filter_upwards with t
    simp only [Program.amp]
    rw [lin (p.amp false t),lin (q.amp false t),lin (_ + _) (_ + _),add_smul,add_smul]
    abel
  | scale c p hp =>
    rw [Program.value,hp,← integral_smul]
    apply integral_congr_ae
    filter_upwards with t
    simp only [Program.amp]
    rw [lin (p.amp false t),lin (c * _) (c * _),smul_add,smul_smul,smul_smul]

/-- A cubic potential program gives the integral of the actual amplitude pair. -/
theorem quadratic_eq {θ : ℝ} (ht : θ ∈ Ioo 0 π) (s : ℝ) (p : Program) :
    quadratic θ s p = ∫ t in Icc (-θ) θ,
      cubic (low s) (row θ) (p.amp false t) (p.amp true t) t := by
  apply evaluate _ (fun a b => (regular ht s a b).1)
  intro a b t
  ext <;> simp [cubic,Frame.pull] <;> ring

/-- A quintic program gives the integral of its circularly averaged response. -/
theorem quartic_eq {θ : ℝ} (ht : θ ∈ Ioo 0 π) (s : ℝ) (p : Program) :
    quartic θ s p = ∫ t in Icc (-θ) θ,
      quintic (low s) (row θ) (p.amp false t) (p.amp true t) t := by
  apply evaluate _ (fun a b => (regular ht s a b).2)
  intro a b t
  simp [quintic]
  ring

/-- Evaluate a quadratic jet on one chosen displacement. -/
def form (q : Quad) (x y : ℝ) := q.1*x^2+2*q.2.1*x*y+q.2.2*y^2

/-- Actual gradient of A Re(z³)/3 + B Im(z³)/3. -/
def force (A B x y : ℝ) : ℝ × ℝ :=
  (A*(x^2-y^2)+2*B*x*y,B*(x^2-y^2)-2*A*x*y)

/-- Pullback, polarization and adjoint pairing agree in every direction. -/
theorem form_cubic (L : ℝ → Frame) (v : ℝ → Row) (A B x y t : ℝ) :
    let F := force A B ((L t).a*x+(L t).b*y) ((L t).c*x+(L t).d*y)
    form (cubic L v A B t) x y = (v t).p*F.1+(v t).q*F.2 := by
  simp only [form,force,cubic,Frame.pull]
  ring

end PlasmaLean.Circular.Control

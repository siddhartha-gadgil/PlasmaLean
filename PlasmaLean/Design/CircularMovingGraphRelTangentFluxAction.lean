/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelTangentFluxTest

/-! # Uniform action error away from the two leading flux terms -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval ContDiff
namespace Conduction.Transit.Flux
open Rel.Average Rel.Kernel.Local.Reaction Pulse RelJump

variable {h b R z t T L e a : ℝ} {p x u : Space}


open Bath

def velocityWeight (e a : ℝ) (y : Species.Momentum) :=
  gate e a y.1 y.2 * normal y.1 y.2

def lateral (pr : 0 < R) (z b h : ℝ) (x : Space) :=
  cap pr x * (kernel z b x - kernel z (h/2) x)

def size (D H : Flight.Field) (t : ℝ) (x : Space) := ‖D.val t x‖ + ‖H.val t x‖

def totalAction (e : ℝ) (angle : Fin 6 → ℝ → ℝ) (δ : ℝ)
    (D H : Flight.Field) (φ : Weight) (t : ℝ) (q : Phase) :=
  eval (jumpWeight angle δ φ) t q + eval (stream masses (charges e) D H φ) t q

def baseError (C K e : ℝ) := primitiveCap * (C + ‖charges e‖ * K)
def fieldError (C e : ℝ) := primitiveCap * C * ‖charges e‖

variable (pr : 0 < R) {angle : Fin 6 → ℝ → ℝ} {δ C K : ℝ}
    {c : Space} {D H : Flight.Field}

theorem baseError_pos (pc : 0 ≤ C) (pk : 0 ≤ K) (e : ℝ) : 0 ≤ baseError C K e :=
  mul_nonneg primitiveCap_pos (add_nonneg pc (mul_nonneg (norm_nonneg _) pk))

theorem fieldError_pos (pc : 0 ≤ C) (e : ℝ) : 0 ≤ fieldError C e :=
  mul_nonneg (mul_nonneg primitiveCap_pos pc) (norm_nonneg _)

theorem lateral_off (pb : 0 < b) (bh : b ≤ h) (hx : x ∉ patch (R+1) z (2*h)) :
    lateral pr z b h x = 0 := by
  rw [lateral]
  by_cases k : x ∈ closedBall (0:Space) (R+1)
  · have p := pb.trans_le bh
    have j : 2*h ≤ |x 1-z| := le_of_not_ge fun g => hx ⟨k,g⟩
    have d : 2*b ≤ |x 1-z| := by linarith
    have u := kernel_zero (z:=z) (x:=x) (by positivity) d
    rw [mul_div_cancel_left₀ b two_ne_zero] at u
    rw [u,kernel_zero p (show h ≤ |x 1-z| by linarith),sub_zero,mul_zero]
  rw [cap_off pr k,zero_mul]

theorem action_off (pb : 0 < b) (bh : b ≤ h) (hx : x ∉ patch (R+1) z (2*h))
    (ht : t ∈ Icc (0:ℝ) 10) (y : Species.Momentum) (hp : y.2 ∈ closedBall 0 L) :
    totalAction e angle δ D H (Sample.offsetTest c (probe pr z b h L e a)) t (x+c,y) = 0 := by
  obtain ⟨i,p⟩ := y
  rw [totalAction,probe_jump pr ht hp,probe_stream pr ht hp,
    strip_off pr pb bh hx,derivative_off pr pb bh hx]
  simp

theorem action_bound (u : GateBound e a L angle C) (pδ : 0 < δ)
    (v : ∀ x, ‖fderiv ℝ (cap pr) x‖ ≤ K) (ht : t ∈ Icc (0:ℝ) 10)
    (y : Species.Momentum) (hp : y.2 ∈ closedBall 0 L) :
    ‖totalAction e angle δ D H (Sample.offsetTest c (probe pr z b h L e a)) t (x+c,y)
      - lateral pr z b h x * velocityWeight e a y‖ ≤
      baseError C K e + fieldError C e * size D H t (x+c) := by
  obtain ⟨i,p⟩ := y
  let Y := strip pr z b h x
  let W := kick e i p (D.val t (x+c)) (H.val t (x+c))
  let J := AngleTest.operator (gate e a i) p (angle i ‖p‖) δ
  let G := fderiv ℝ (gate e a i) p W
  let B := fderiv ℝ (cap pr) x (V (masses i) p)
  let Z := size D H t (x+c)
  have l : ‖B‖ ≤ K :=
    ((fderiv ℝ (cap pr) x).le_opNorm _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (V_bound (masses_pos i) p)).trans (v _))
  have b₀ : ‖G‖ ≤ C * (‖charges e‖ * Z) :=
    ((fderiv ℝ (gate e a i) p).le_opNorm _).trans
      (mul_le_mul (u.deriv i p hp) (kick_bound _ _ _ _ _) (norm_nonneg _) u.pos)
  have d₀ : ‖J‖ ≤ C := by rw [Real.norm_eq_abs]; exact u.jump _ _ hp _ pδ
  have pY : ‖Y‖ ≤ primitiveCap := strip_norm pr _
  have pj : ‖Y * J‖ ≤ primitiveCap * C := by
    rw [norm_mul]
    exact mul_le_mul pY d₀ (norm_nonneg _) primitiveCap_pos
  have pg : ‖Y * G‖ ≤ primitiveCap * (C * (‖charges e‖ * Z)) := by
    rw [norm_mul]
    exact mul_le_mul pY b₀ (norm_nonneg _) primitiveCap_pos
  have pb : ‖gate e a i p * (opening z b h x * B)‖ ≤ ‖charges e‖ * (primitiveCap * K) := by
    rw [norm_mul,norm_mul]
    exact mul_le_mul (gate_norm _ _ _ _)
      (mul_le_mul (primitive_bound _ _) l (norm_nonneg _) primitiveCap_pos)
      (by positivity) (norm_nonneg _)
  rw [totalAction,probe_jump pr ht hp,probe_stream pr ht hp,strip_deriv,lateral,velocityWeight]
  change ‖Y*J + (Y*G + gate e a i p * (_ + opening z b h x * B)) -
    _ * (gate e a i p * V (masses i) p 1)‖ ≤ baseError C K e + fieldError C e * Z
  rw [show Y*J + (Y*G + gate e a i p * (cap pr x * (kernel z b x - kernel z (h/2) x) *
    V (masses i) p 1 + opening z b h x * B)) - _ =
      Y*J + (Y*G + gate e a i p * (opening z b h x * B)) by ring]
  exact ((norm_add_le _ _).trans (add_le_add pj ((norm_add_le _ _).trans
    (add_le_add pg pb)))).trans_eq (by unfold baseError fieldError; ring)

end Conduction.Transit.Flux
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

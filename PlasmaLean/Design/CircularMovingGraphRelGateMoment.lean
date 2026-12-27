/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelTransferPhysical

/-! # Continuous momentum tests for activated transfer -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Transfer
open Fields Set MeasureTheory Filter Topology Metric Mild Flight.Species RelFiber
open Kernel.Local.Reaction (place place_meas place_integral)
open scoped ENNReal NNReal
open Kernel.Local.Reaction (place_integrable Activation)
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
namespace Window
variable (w : Window) {m cap : ℝ} (a : Profile m cap) (i j : Fin 6)

def source (u : Cell) (y : Flight.Species.Momentum) :=
  w.number i u * place j a.density y - place i w.χ y * u y

def changeMoment (u : Cell) (φ : Flight.Species.Momentum → ℝ) :=
  w.number i u * (∫ x, a.density x * φ (j,x)) - (∫ x, w.χ x * u (i,x) * φ (i,x))

theorem source_test {u : Cell} (h : Box w.M u) (φ : Flight.Species.Momentum → ℝ)
    (c : ∀ l, Continuous (fun x => φ (l,x))) :
    Integrable (fun y => w.source a i j u y * φ y) μ ∧
    (∫ y, w.source a i j u y * φ y ∂μ) = w.changeMoment a i j u φ := by
  have b : Integrable (place j (fun x => a.density x * φ (j,x))) μ := place_integrable (((a.window.smooth.continuous).mul (c j)).integrable_of_hasCompactSupport
    (a.window.compact.mul_right)) j
  have d : Integrable (place i (fun x => w.χ x * u (i,x) * φ (i,x))) μ := by
    have l := (w.reset a i j).take_int u
    change Integrable (fun y => place i w.χ y * clip w.M u y) μ at l
    rw [h.fix] at l
    obtain ⟨C,hC⟩ := (isCompact_closedBall (0:Space) w.W).exists_bound_of_continuousOn
      (c i).continuousOn
    have e : place i (fun x => w.χ x * u (i,x) * φ (i,x)) =
        fun y => (place i w.χ y * u y) * φ (i,y.2) := by
      ext ⟨k,x⟩
      by_cases z : k = i <;> simp [place,z]
    rw [e]
    apply (l.norm.mul_const C).mono' (l.aestronglyMeasurable.mul
      (((c i).comp continuous_snd).aestronglyMeasurable))
    filter_upwards with y
    change ‖place i w.χ y * u y * φ (i,y.2)‖ ≤ _
    rw [norm_mul]
    by_cases z : y.2 ∈ closedBall 0 w.W
    · exact mul_le_mul_of_nonneg_left (hC _ z) (norm_nonneg (place i w.χ y * u y))
    simp [place,w.cut _ z]
  have eq : (fun y => w.source a i j u y * φ y) = fun y =>
      w.number i u * place j (fun x => a.density x * φ (j,x)) y -
        place i (fun x => w.χ x * u (i,x) * φ (i,x)) y := by
    ext ⟨k,x⟩
    simp only [source,place]
    split_ifs <;> subst_vars <;> ring
  rw [eq]
  refine ⟨(b.const_mul _).sub d,?_⟩
  rw [integral_sub (b.const_mul _) d,integral_const_mul,place_integral,place_integral]
  rfl

theorem reset_test (r : Rate (w.reset a i j) 1) (t : ℝ) {u : Cell} (h : Box w.M u)
    (φ : Flight.Species.Momentum → ℝ) (c : ∀ l, Continuous (fun x => φ (l,x))) :
    (∫ y, (r.gain t u - (r.max:ℝ) • u : Cell) y * φ y ∂μ) =
      r.val t u * w.changeMoment a i j u φ := by
  rw [← (w.source_test a i j h φ c).2,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [w.reset_eq a i j r t h,Lp.coeFn_sub (r.gain t u) ((r.max:ℝ) • u),
    Lp.coeFn_smul (r.max:ℝ) u] with y e d f
  rw [d,Pi.sub_apply,f,Pi.smul_apply,smul_eq_mul,e,add_sub_cancel_left,mul_assoc]
  rfl

variable (v : Window) (b : Calibrated) (r : Rate (w.alpha b) 1)
  (l : Rate (v.cold b) 1) (k : Rate (v.hot b) 1)

def net (t : ℝ) (u : Cell) : Cell :=
  r.gain t u + (l.gain t u + k.gain t u) -
    ((r.max:ℝ) + ((l.max:ℝ) + (k.max:ℝ))) • u

theorem net_ae (t : ℝ) {u : Cell} (h : Box w.M u) (g : Box v.M u) :
    ∀ᵐ y ∂μ, w.net v b r l k t u y =
      r.val t u * w.source b.ash 4 3 u y +
      l.val t u * v.source b.low 2 2 u y +
      k.val t u * v.source b.high 2 2 u y := by
  let σ := (r.max:ℝ) + ((l.max:ℝ) + (k.max:ℝ))
  unfold net
  filter_upwards [w.reset_eq b.ash 4 3 r t h,v.reset_eq b.low 2 2 l t g,
    v.reset_eq b.high 2 2 k t g,
    Lp.coeFn_sub (r.gain t u + (l.gain t u + k.gain t u)) (σ • u),
    Lp.coeFn_smul σ u,Lp.coeFn_add (r.gain t u) (l.gain t u + k.gain t u),
    Lp.coeFn_add (l.gain t u) (k.gain t u)] with y a₁ a₂ a₃ e₁ e₂ e₃ e₄
  erw [e₁,Pi.sub_apply,e₂,Pi.smul_apply,smul_eq_mul,e₃,Pi.add_apply,e₄,Pi.add_apply,a₁,a₂,a₃]
  unfold source σ
  ring

theorem triple_ae (t : ℝ) {u : Cell} (h : Box w.M u) (g : Box v.M u) :
    ∀ᵐ y ∂μ, (r.gain t u + (l.gain t u + k.gain t u) : Cell) y -
      ((r.max:ℝ) + ((l.max:ℝ) + (k.max:ℝ))) * u y =
      r.val t u * w.source b.ash 4 3 u y +
      l.val t u * v.source b.low 2 2 u y +
      k.val t u * v.source b.high 2 2 u y := by
  let σ := (r.max:ℝ) + ((l.max:ℝ) + (k.max:ℝ))
  filter_upwards [w.net_ae v b r l k t h g,
    Lp.coeFn_sub (r.gain t u + (l.gain t u + k.gain t u)) (σ • u),
    Lp.coeFn_smul σ u] with y e d f
  unfold net at e
  rw [d,Pi.sub_apply,f,Pi.smul_apply,smul_eq_mul] at e
  exact e

theorem net_test (t : ℝ) {u : Cell} (h : Box w.M u) (g : Box v.M u)
    (φ : Flight.Species.Momentum → ℝ) (c : ∀ i, Continuous (fun x => φ (i,x))) :
    Integrable (fun y => w.net v b r l k t u y * φ y) μ ∧
    (∫ y, w.net v b r l k t u y * φ y ∂μ) =
      r.val t u * w.changeMoment b.ash 4 3 u φ +
      l.val t u * v.changeMoment b.low 2 2 u φ +
      k.val t u * v.changeMoment b.high 2 2 u φ := by
  obtain ⟨a₁,d₁⟩ := w.source_test b.ash 4 3 h φ c
  obtain ⟨a₂,d₂⟩ := v.source_test b.low 2 2 g φ c
  obtain ⟨a₃,d₃⟩ := v.source_test b.high 2 2 g φ c
  have e : (fun y => w.net v b r l k t u y * φ y) =ᵐ[μ] fun y =>
      r.val t u * (w.source b.ash 4 3 u y * φ y) +
      l.val t u * (v.source b.low 2 2 u y * φ y) +
      k.val t u * (v.source b.high 2 2 u y * φ y) := by
    filter_upwards [w.net_ae v b r l k t h g] with y a
    simp only [a,add_mul,mul_assoc]
  have f := a₁.const_mul (r.val t u)
  have o := a₂.const_mul (l.val t u)
  have j' := a₃.const_mul (k.val t u)
  refine ⟨(((f.add o).add j').congr e.symm),?_⟩
  rw [integral_congr_ae e,integral_add (show Integrable (fun y => r.val t u * (w.source b.ash 4 3 u y * φ y) + l.val t u * (v.source b.low 2 2 u y * φ y)) μ from f.add o) j',integral_add f o,integral_const_mul,
    integral_const_mul,integral_const_mul,d₁,d₂,d₃]

def kineticTest (y : Flight.Species.Momentum) := shellK (masses y.1) y.2

theorem net_energy {e₀ : ℝ} (p : 0 < e₀) (θ : Activation 1) (C D : Power)
    {J : ℝ} (jp : 0 ≤ J) (cap' : ∀ t u, θ.value t u * w.number 4 u ≤ J)
    (act : v.Active b e₀ θ) (t : ℝ) {u : Cell} (h : Box w.M u) (g : Box v.M u) :
    (∫ y, w.net v b (w.three b θ jp cap') (v.coldRate b p θ C) (v.hotRate b p θ D)
        t u y * kineticTest y ∂μ) =
      θ.value t u * (D.val t u - C.val t u) + 3 * θ.value t u *
        (w.number 4 u * 22.5 - ∫ x, w.χ x * u (4,x) * shellK Collision.A x) := by
  have c : ∀ i, Continuous (fun x => kineticTest (i,x)) :=
    fun i => (shellK_smooth (masses_pos i)).continuous
  rw [(w.net_test v b (w.three b θ jp cap') (v.coldRate b p θ C)
    (v.hotRate b p θ D) t h g kineticTest c).2,← v.budget b p θ C D act t g,← b.slow]
  unfold changeMoment
  rw [kinetic,g.fix]
  rw [add_comm (_ + _) _,add_assoc,add_comm ((w.three b θ jp cap').val t u * _) _]
  rfl

end Window
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Transfer

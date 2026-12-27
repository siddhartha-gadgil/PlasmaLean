/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnReaction
/-! # Joint Lipschitz calculus for the direct physical sources -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff
open Planar Flight Flight.Species Rel.Kernel Kernel.Local Kernel.Local.Reaction Rel.Transfer
open scoped NNReal

namespace Direct
variable {C L : ℝ} (s : Sensors) (d : Calibrated) (P : Parameters)
    (i : Fin 6)

def reset (v : Window) {m R : ℝ} (b : Profile m R) (j k i : Fin 6) : Expr :=
  fun u p z => v.number j u * place k b.density (i,p) - place j v.χ (i,p) * z

include d in
theorem reset_good (v : Window) (c : ContDiff ℝ ∞ v.χ)
    {m R : ℝ} (b : Profile m R) (j k : Fin 6) (C : ℝ) :
    Good C (reset v b j k i) := by
  have h := HasCompactSupport.intro (isCompact_closedBall _ _) v.cut
  exact ((Good.scalar (v.number_reg d j)).mul (Good.slot i k
    (Good.spatial (b.window.smooth.of_le (by simp)) b.window.compact))).sub
    ((Good.slot i j (Good.spatial (c.of_le (by simp)) h)).mul (Good.density C))

def loss (P : Parameters) (i : Fin 6) : Expr :=
  fun u x z =>
    place 0 (fun p => z * Kernel.Local.hazard cap (scaledRate P.c P.q) (feed P u 1) p) (i,x) +
    place 1 (fun p => z * Kernel.Local.hazard cap (scaledRate P.c P.q ∘ Prod.swap)
      (feed P u 0) p) (i,x)

theorem loss_good (C : ℝ) : Good C (loss P i) := by
  have h : ContDiff ℝ 1 (scaledRate P.c P.q) :=
    contDiff_const.mul ((accepted_smooth P.c).of_le (by simp))
  have k : HasCompactSupport (scaledRate P.c P.q) := (accepted_compact P.c).mul_left
  exact (Good.slot i 0 ((Good.density C).mul (Good.collision P 1 h k))).add
    (Good.slot i 1 ((Good.density C).mul (Good.collision P 0
      (h.comp (contDiff_snd.prodMk contDiff_fst)) (k.comp_homeomorph (Homeomorph.prodComm _ _)))))

def expression : Expr := fun u x z =>
  (s.alphaRate d).val 0 u * reset s.w d.ash 4 3 i u x z +
  (s.coldRate d P).val 0 u * reset s.v d.low 2 2 i u x z +
  (s.hotRate d).val 0 u * reset s.v d.high 2 2 i u x z -
  (s.theta d).value 0 u * loss P i u x z

theorem expression_good (a : ContDiff ℝ ∞ s.w.χ) (b : ContDiff ℝ ∞ s.v.χ) (C : ℝ) :
    Good C (expression s d P i) :=
  ((((Good.rate _).mul (reset_good d i s.w a d.ash 4 3 C)).add
    ((Good.rate _).mul (reset_good d i s.v b d.low 2 2 C))).add
    ((Good.rate _).mul (reset_good d i s.v b d.high 2 2 C))).sub
    ((Good.scalar (reg_activation _)).mul (loss_good P i C))

theorem hazard_eq {S : Set Space} {f g : Space → ℝ} (a : f =ᵐ[volume.restrict S] g)
    {k : Space × Space → ℝ} (off : ∀ z, k z ≠ 0 → z.2 ∈ S) (x : Space) :
    Kernel.Local.hazard (volume.restrict S) k f x =
      Kernel.Local.hazard volume k g x := by
  unfold Kernel.Local.hazard
  have eq : (fun y => k (x,y)*f y) =ᵐ[volume.restrict S] (fun y => k (x,y)*g y) :=
    a.mono (fun y hy => congrArg (fun z => k (x,y)*z) hy)
  rw [integral_congr_ae eq]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y h
  have t : k (x,y) = 0 := not_ne_iff.mp fun j => h (off (x,y) j)
  exact (congrArg (fun z => z * g y) t).trans (zero_mul _)

def birth (u : Cell) (x : Space) :=
  rawGate d u * (place 4 (heliumChart.source P.c P.q (fun p => u (0,p))
    (fun p => u (1,p))) (i,x) + place 5 (neutronChart.source P.c P.q
      (fun p => u (0,p)) (fun p => u (1,p))) (i,x))

def direct (u : Cell) (x : Space) := rawLaw d P u (i,x) - birth d P i u x

theorem loss_eq {u : Cell} (a : Fuels P u) (x : Space) :
    loss P i u x (u (i,x)) =
      place 0 (removal volume (scaledRate P.c P.q) (fun p => u (0,p)) (fun p => u (1,p))) (i,x)
      + place 1 (removal volume (scaledRate P.c P.q ∘ Prod.swap) (fun p => u (1,p))
        (fun p => u (0,p))) (i,x) := by
  have j := hazard_eq (S:=fuelBox) (a.fixed 1 (Or.inr rfl)) (k:=scaledRate P.c P.q)
    (fun z nz => (scaled_support P z nz).2) x
  have l := hazard_eq (S:=fuelBox) (a.fixed 0 (Or.inl rfl)) (k:=scaledRate P.c P.q ∘ Prod.swap)
    (fun z nz => (scaled_support P z.swap nz).1) x
  simp only [loss,place,removal,cap,j,l]
  split_ifs <;> simp_all

theorem expression_eq {u : Cell} (h : Box s.v.M u) (j : Ceiling fuels P.A u)
    (a : s.w.χ = Window.alphaGate) (g : ∀ᵐ y ∂μ, s.v.χ y.2 * u y = u y) :
    ∀ᵐ x, direct d P i u x = expression s d P i u x (u (i,x)) := by
  obtain ⟨α,b,c⟩ := s.coefficients d P 0 h
  filter_upwards [species_ae (s.raw_eq d P h j a g) i] with x hx
  rw [direct,← hx,expression,α,b,c,show (s.theta d).value 0 u = _ from s.v.physicalGate_eq d 0 h,
    loss_eq P i (physical_fuels P j le_rfl),birth,← s.raw_gate d h g]
  unfold Sensors.law Kernel.Local.Reaction.physical Window.source reset
  ring

theorem represent (C L : ℝ) (h : 0 ≤ C) :
    ∃ F : Expr, Good C F ∧ ∀ u, Kinetic.Packed P C L u →
      ∀ᵐ x, direct d P i u x = F u x (u (i,x)) := by
  let R := max L (Collision.A + 7000)
  let t := Sensors.radial C h R (le_max_right _ _)
  refine ⟨expression t d P i, expression_good t d P i
    (Window.fast_smooth _ _) (Window.outer_smooth _ _ _) C,?_⟩
  intro u a
  apply expression_eq t d P i a.box a.fuel rfl
  filter_upwards [a.support] with y hy
  by_cases l : y.2 ∈ closedBall (0:Space) L
  · exact congrArg (fun r => r*u y) (Window.outer_plateau C h _ y.2
      ((mem_closedBall_zero_iff.mp l).trans (le_max_left L (Collision.A+7000)))) |>.trans
      (one_mul _)
  simp [hy l]

end Direct
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change

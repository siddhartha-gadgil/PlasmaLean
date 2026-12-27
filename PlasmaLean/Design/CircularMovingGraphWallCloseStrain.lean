/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallCloseNorm

/-! # Closability of the fixed-wall perturbation operator -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallClose

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space} {X Y : ℕ → Space → Space} {f g : ℕ → Label}
    {v : TraceVacuum l j A B G F}
    {T : ℕ → ShellL2 (W \ core v.S v.w)}

private theorem half_upper (u : WallData v H μ p q b i o U V D W Ψ C)
    {f g : Label} {X Y : Space → Space} (d : PlasmaMotion i o Ψ f g X Y)
    {T : ShellL2 (W \ core v.S v.w)} (ls : WallResponse v H W g T) :
    i.loadHalf f + o.loadHalf g ≤ C * wallMagnetic v W X Y T := by
  obtain ⟨Ω,vac,sub,ej⟩ := u.pressure.2.2.1
  obtain ⟨Z,z⟩ := d.launch u.ref.oo u.wall.op (by rw [u.outer]; exact u.gap)
  obtain ⟨M,h,_⟩ := wall_minimum v u.ref u.axis u.reg u.first u.last u.inner u.outer u.wall.op
    u.wall.cp u.wall.inside u.gap vac sub ej u.lower z
  have eq := (u.stable _ _ _ _ d).1.unique ls (show WallResponse v H W g M from h.1)
  rw [eq]
  exact h.2.2

private theorem jumps (u : WallData v H μ p q b i o U V D W Ψ C) :
    Continuous (normalJump (torusMap v.R v.z) (movedNormal Ψ i) v.F v.G) ∧
    Continuous (normalJump (torusMap v.S v.w) (movedNormal Ψ o) v.G (H+v.correction.Y)) := by
  obtain ⟨Ω,vac,sub,_⟩ := u.pressure.2.2.1
  have ki : ContDiff ℝ 3 (torusMap v.R v.z) := by
    rw [← u.first]
    exact (u.reg.point_smooth i).of_le (by norm_num)
  have ko : ContDiff ℝ 3 (torusMap v.S v.w) := by
    rw [← u.last]
    exact (u.reg.point_smooth o).of_le (by norm_num)
  exact ⟨normalJump_continuous ki v.dom.inner.immersion (u.reg.normal_smooth i).continuous
    v.coreVac.isOpen v.shellVac.isOpen v.coreVac.contDiffOn v.shellVac.contDiffOn v.dom.inside,
    normalJump_continuous ko v.dom.outer.immersion (u.reg.normal_smooth o).continuous
    v.shellVac.isOpen vac.isOpen v.shellVac.contDiffOn
    ((vac.contDiffOn.of_le (by norm_num)).add v.correction.cy.contDiffOn)
    (fun _ m => ⟨(v.dom.outside m).1,sub (v.dom.outside m).2⟩)⟩

theorem zero_norm (u : WallData v H μ p q b i o U V D W Ψ C)
    (d : ∀ n, PlasmaMotion i o Ψ (f n) (g n) (X n) (Y n))
    (ls : ∀ n, WallResponse v H W (g n) (T n))
    (mx : Strong (core v.R v.z) (fun n => frozen (X n) v.F) 0)
    (my : Strong (core v.S v.w \ core v.R v.z) (fun n => frozen (Y n) v.G) 0)
    (dx : Strong (core v.R v.z) (fun n => fieldDiv (X n)) 0)
    (dy : Strong (core v.S v.w \ core v.R v.z) (fun n => fieldDiv (Y n)) 0)
    (lt : Tendsto T atTop (𝓝 0)) :
    Tendsto (fun n => i.loadHalf (f n) + o.loadHalf (g n)) atTop (𝓝 0) ∧
    ∀ γ : ℝ, Tendsto (fun n => wallQuadratic v H i o Ψ W (f n) (g n)
      (X n) (Y n) (T n) μ γ p q) atTop (𝓝 0) := by
  have tv : Strong (W \ core v.S v.w) (fun n => (T n : Space → Space)) 0 := by
    refine ⟨fun n => Lp.memLp (T n),lt.congr' ?_⟩
    filter_upwards with n
    exact (Lp.ext (Lp.memLp (T n)).coeFn_toLp).symm
  have e : Tendsto (fun n => wallMagnetic v W (X n) (Y n) (T n)) atTop (𝓝 0) := by
    simpa only [add_zero,wallMagnetic,Load.energy] using (mx.energy.add my.energy).add tv.energy
  have h := e.const_mul C
  rw [mul_zero] at h
  have half := squeeze_zero (fun n => add_nonneg (i.loadHalf_nonneg (f n)) (o.loadHalf_nonneg (g n)))
    (fun n => half_upper u (d n) (ls n)) h
  refine ⟨half,?_⟩
  intro γ
  have a := squeeze_zero (fun n => i.loadHalf_nonneg (f n))
    (fun n => le_add_of_nonneg_right (o.loadHalf_nonneg (g n))) half
  have b := squeeze_zero (fun n => o.loadHalf_nonneg (g n))
    (fun n => le_add_of_nonneg_left (i.loadHalf_nonneg (f n))) half
  have c (n) : ContDiff ℝ 1 (f n) ∧ Periodic (f n) ∧ ContDiff ℝ 1 (g n) ∧ Periodic (g n) := by
    obtain ⟨Z,z⟩ := (d n).launch u.ref.oo u.wall.op (by rw [u.outer]; exact u.gap)
    exact z.labels u.reg
  have m := potential_zero i (jumps u).1 (fun n => (c n).1) (fun n => (c n).2.1) a
  have n := potential_zero o (jumps u).2 (fun n => (c n).2.2.1) (fun n => (c n).2.2.2) b
  have p₁ := dx.energy.const_mul (γ*p)
  have p₂ := dy.energy.const_mul (γ*q)
  simpa only [wallQuadratic,wallCompression,add_zero,mul_zero,Real.norm_eq_abs,sq_abs] using
    (((e.add m).add n).const_mul μ⁻¹).add (p₁.add p₂)


/-- On the selected physical winding the strain norm vanishes for every
sequence tending to zero in displacement mass with convergent volume
strains. The half-order traces need no independent convergence assumption. -/
theorem closable (u : WallData v H μ p q b i o U V D W Ψ C)
    (d : ∀ n, PlasmaMotion i o Ψ (f n) (g n) (X n) (Y n))
    (ls : ∀ n, WallResponse v H W (g n) (T n))
    (x : Strong (core v.R v.z) X 0)
    (y : Strong (core v.S v.w \ core v.R v.z) Y 0)
    {u₁ : ShellL2 (core v.R v.z)} {u₂ : ShellL2 (core v.S v.w \ core v.R v.z)}
    {p₁ : L2box (core v.R v.z) ℝ} {p₂ : L2box (core v.S v.w \ core v.R v.z) ℝ}
    {t : ShellL2 (W \ core v.S v.w)}
    (mx : Strong (core v.R v.z) (fun n => frozen (X n) v.F) u₁)
    (my : Strong (core v.S v.w \ core v.R v.z) (fun n => frozen (Y n) v.G) u₂)
    (dx : Strong (core v.R v.z) (fun n => fieldDiv (X n)) p₁)
    (dy : Strong (core v.S v.w \ core v.R v.z) (fun n => fieldDiv (Y n)) p₂)
    (lt : Tendsto T atTop (𝓝 t)) :
    u₁ = 0 ∧ u₂ = 0 ∧ p₁ = 0 ∧ p₂ = 0 ∧ t = 0 ∧
    Tendsto (fun n => i.loadHalf (f n) + o.loadHalf (g n)) atTop (𝓝 0) ∧
    ∀ γ : ℝ, Tendsto (fun n => wallQuadratic v H i o Ψ W (f n) (g n)
      (X n) (Y n) (T n) μ γ p q) atTop (𝓝 0) := by
  obtain ⟨Ω,vac,sub,_⟩ := u.pressure.2.2.1
  choose Z z using fun n => (d n).launch u.ref.oo u.wall.op (by rw [u.outer]; exact u.gap)
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := physical v u.ref u.axis u.reg u.last u.inner u.outer
    u.wall.cp u.gap vac sub z x y mx my dx dy lt (ls := ls)
  exact ⟨rfl,rfl,rfl,rfl,rfl,zero_norm u d ls mx my dx dy lt⟩

end WallClose
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

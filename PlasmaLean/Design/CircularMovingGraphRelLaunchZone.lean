/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelLaunchPacket
public import PlasmaLean.Design.CircularMovingGraphRelKineticWall

/-! # Two-cell launch for the six-species kinetic evolution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Flight.Species
open Fields Set MeasureTheory Filter Topology Metric Mild
open scoped ENNReal

open Kernel Real
open PlasmaLean.Circular.Construction.Flow.Persist.Burn

def charges (e : ℝ) : Fin 6 → ℝ := ![e,e,-e,2*e,2*e,0]

def masses : Fin 6 → ℝ := ![Collision.D,Collision.T,restEnergy Bosch.electron,
  Collision.A,Collision.A,Collision.N]

theorem masses_pos (i : Fin 6) : 0 < masses i := by
  have a : 0 < restEnergy Bosch.electron := by linarith [mass_bounds.1]
  obtain ⟨h,k,l,j⟩ := Collision.positive
  fin_cases i <;> simp [masses,h,k,l,j,a]

variable {a : Preparation} {c N : ℝ} (z : Zone a c N)

def initialLaw : Fin 6 → Measure Space :=
  ![z.deuterons 0,z.tritons 0,z.electronFlow 0,z.slow 0,z.helium 0,z.neutral 0]

theorem initial_counts :
    (fun i => (initialLaw z i).real univ) = ![1/2,1/2,1,0,0,0] := by
  have h : (0:ℝ) ∈ Icc 0 10 := by simp
  obtain ⟨d,t,u,e⟩ := z.particle_counts h
  have n := (z.emissions h).2.1
  rw [z.s.zb] at d t u n
  have s : (z.slow 0).real univ = 0 := by
    linarith only [u,measureReal_nonneg (μ:=z.slow 0) (s:=univ),
      measureReal_nonneg (μ:=z.helium 0) (s:=univ)]
  have f : (z.helium 0).real univ = 0 := by linarith
  funext i
  fin_cases i <;> simp [initialLaw,d,t,z.electronFlow_eq h,e,s,f,n]

def packets (i : Fin 6) : Packet (initialLaw z i) := by
  have h : (0:ℝ) ∈ Icc 0 10 := by simp
  have s : z.slow 0 = 0 := by
    have j : z.control.ash 0 = 0 := by
      change z.s.burn 0 - z.s.fast 0 = 0
      rw [z.s.zb,z.s.zf,sub_zero]
    rw [Zone.slow,j,ENNReal.ofReal_zero,zero_smul]
  have f : z.helium 0 = 0 := by
    have : IsFiniteMeasure (z.helium 0) := (populations z.d).1.2.1 0
    exact Measure.measure_univ_eq_zero.mp ((measureReal_eq_zero_iff).mp
      (congrFun (initial_counts z) 4))
  have n : z.neutral 0 = 0 := by
    have : IsFiniteMeasure (z.neutral 0) := (populations z.d).2.2.1 0
    exact Measure.measure_univ_eq_zero.mp ((measureReal_eq_zero_iff).mp
      (congrFun (initial_counts z) 5))
  apply Classical.choice
  fin_cases i <;> constructor
  · exact Packet.ion a.ht (by norm_num [Bosch.D] : 0 < Bosch.D) Collision.positive.1 z.d.init₁
  · exact Packet.ion a.ht (by norm_num [Bosch.Tm] : 0 < Bosch.Tm) Collision.positive.2.1 z.d.init₂
  · change Packet (z.electronFlow 0)
    rw [z.electronFlow_eq h]
    exact Packet.electron _
  · change Packet (z.slow 0)
    rw [s]
    exact Packet.empty
  · change Packet (z.helium 0)
    rw [f]
    exact Packet.empty
  · change Packet (z.neutral 0)
    rw [n]
    exact Packet.empty

def distribution (d : ℝ) (y : Momentum) := d * (packets z y.1).f y.2

theorem dist_cont (d : ℝ) : Continuous (distribution z d) := by
  rw [continuous_iff_continuousAt]
  intro y
  have c := (((packets z y.1).c.comp (continuous_snd : Continuous
    (Prod.snd : Momentum → Space))).const_mul d)
  exact c.continuousAt.congr ((continuous_fst.continuousAt.eventually
    (isOpen_discrete {_} |>.mem_nhds rfl)).mono fun x e => by
      change d * (packets z y.1).f x.2 = d * (packets z x.1).f x.2
      rw [show x.1 = y.1 from e])

theorem dist_compact (d : ℝ) : HasCompactSupport (distribution z d) := by
  refine HasCompactSupport.intro (isCompact_univ.prod
    (isCompact_iUnion (fun i => (packets z i).k))) ?_
  intro y h
  unfold distribution
  rw [show (packets z y.1).f y.2 = 0 from Classical.byContradiction fun ne =>
    h ⟨mem_univ _,mem_iUnion.mpr ⟨_,subset_tsupport _ ne⟩⟩,mul_zero]

theorem dist_eval (d : ℝ) (i : Fin 6) (g : Space → ℝ) (mg : Measurable g) :
    (∫ x, distribution z d (i,x)*g x) = d * ∫ x, g x ∂initialLaw z i := by
  simp only [distribution,mul_assoc,integral_const_mul,(packets z i).eval _ mg]

theorem dist_neutral (d e : ℝ) :
    (∫ y, distribution z d y * charges e y.1 ∂μ) = 0 := by
  have c : Continuous (fun y : Momentum => distribution z d y * charges e y.1) :=
    (dist_cont z d).mul ((continuous_of_discreteTopology : Continuous (charges e)).comp continuous_fst)
  have k : HasCompactSupport (fun y : Momentum => distribution z d y * charges e y.1) :=
    (dist_compact z d).mul_right
  rw [integral_prod _ (c.integrable_of_hasCompactSupport k), integral_count]
  have eq (i : Fin 6) := dist_eval z d i (fun _ => charges e i) measurable_const
  simp_rw [eq, integral_const,smul_eq_mul]
  have a (i : Fin 6) : (initialLaw z i).real univ = ![1/2,1/2,1,0,0,0] i := congrFun (initial_counts z) i
  simp [a,Fin.sum_univ_succ,charges]
  ring

def initialSeed (e d : ℝ) (hd : 0 ≤ d) : Seed (charges e) :=
  ⟨distribution z d,dist_cont z d,dist_compact z d,
    fun y => mul_nonneg hd ((packets z y.1).p y.2),dist_neutral z d e⟩

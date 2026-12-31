/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveSeed

/-! # Local field control through the unrestricted physical approximations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Wave
open Onset
variable {K t : ℝ} {Z : Species.Phase → ℝ}


open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior
open Average
namespace Release
variable {a : Fin 6 → ℝ} {K₀ C : ℝ} {H : Species.Phase → ℝ}

variable (r : Physical d L hi α K)

def firstState (n : ℕ) (t : ℝ) :=
  (r.evolution.run n).u (projIcc 0 10 (by norm_num) t)

def sourceCap (_d : Loaded b W S w Λ) (L : ℝ) :=
  CapLocal.ceiling (charges (chargeUnit ε)) (b.P.A+10*b.N) L

def launchRate (d : Loaded b W S w Λ) (L R : ℝ) :=
  Real.sqrt (volume.real (ball (0:Space) (R+1))) * sourceCap d L + ‖entry d‖

theorem field_time (R : ℝ) (n : ℕ) (p : 1 ≤ (r.evolution.run n).time)
    (ht : t ∈ Icc (0:ℝ) 1) :
    ‖localization 0 R (firstState r n t - field v d.width d.length)‖ ≤ t * launchRate d L R := by
  let m := r.evolution.run n
  let k := r.evolution.k n
  let z := m.pulse.evolution
  let j := Mild.emission masses (charges (chargeUnit ε)) masses_pos m.time z.equation.cont
  let G := MaxwellGroup.extend m.pos.le (k.drive j)
  have pk : 0 ≤ sourceCap d L := CapLocal.ceiling_pos _ b.box _
  have h (z₀ : ℝ) : ∀ᵐ a, ‖G z₀ a‖ ≤ sourceCap d L := by
    let s := projIcc 0 m.time m.pos.le z₀
    have q := (z.box s.val s.property).mono
      (add_le_add_right (mul_le_mul_of_nonneg_right (s.property.2.trans m.le)
        m.source.safe.growth) b.P.A)
    have j := CapLocal.bounded_moments masses (charges (chargeUnit ε)) masses_pos q
      (m.support _ s.property)
    let c := Species.current masses (charges (chargeUnit ε)) masses_pos (m.f s.val)
    change ∀ᵐ a, ‖(-k.source c) a‖ ≤ sourceCap d L
    filter_upwards [Lp.coeFn_neg (k.source c), CapLocal.source_cap k
      (LaunchCap.mass (r.evolution.unit n)) pk (j.mono fun _ x => x.2)] with a i l
    rw [i,Pi.neg_apply,norm_neg]
    exact l
  have a : firstState r n t = forced (field v d.width d.length) G t := by
    have s : t ∈ Icc 0 m.time := Icc_subset_Icc_right p ht
    rw [firstState,projIcc_of_mem _ (Icc_subset_Icc_right m.le s)]
    exact z.field.equation ⟨t,s⟩
  rw [a]
  exact local_time R ht (hold d ht.1) (extend_cont _ _) h pk

def initialTotal (d : Loaded b W S w Λ) :=
  field v d.width d.length + coilState (incident_mem v d.length)

def delta (n : ℕ) (t : ℝ) :=
  (r.evolution.k n).blend (firstState r n t + coilState (incident_mem v d.length)) -
    initialTotal d

def Eₙ (n : ℕ) (t : ℝ) :=
  (Species.E (r.evolution.k n) (by norm_num : (0:ℝ) ≤ 10) (r.evolution.run n).u).val t

def Bₙ (n : ℕ) (t : ℝ) :=
  (Species.B (r.evolution.k n) (by norm_num : (0:ℝ) ≤ 10)
    (r.evolution.run n).D (r.evolution.run n).u).val t

theorem delta_ae (n : ℕ) (t : ℝ) :
    ∀ᵐ a, readE (delta r n t a) = Eₙ r n t a ∧
      readB (delta r n t a) = Bₙ r n t a - LaunchStress.magnetic v w Λ a := by
  let k := r.evolution.k n
  let g := coilState (incident_mem v d.length)
  let a := field v d.width d.length
  let Y := firstState r n t
  have i := incident_mem v d.length
  filter_upwards [Lp.coeFn_sub (k.blend (Y+g)) (a+g), Lp.coeFn_add a g,
    k.blend_observe (Y+g), field_ae v d.width d.length,coil_ae i] with x e p q c h
  have m : (r.evolution.run n).D.val t x = readB (k.observe g x) := by
    rw [(r.evolution.run n).background,← incident_convolution i k t]
    rfl
  change readE ((k.blend (Y+g) - (a+g)) x) = readE (k.observe Y x) ∧
    readB ((k.blend (Y+g) - (a+g)) x) =
      (readB (k.observe Y x) + (r.evolution.run n).D.val t x) - _
  change a x = _ at c
  change g x = _ at h
  simp only [e,Pi.sub_apply,q,observe_add,p,Pi.add_apply,c,h,map_sub,map_add,
    read_electric,read_magnetic,m,show readE (k.observe g x) = 0 from no_electric i k x,
    sub_zero,add_zero]
  exact ⟨trivial,rfl⟩

theorem delta_time (R : ℝ) (n : ℕ) (p : 1 ≤ (r.evolution.run n).time)
    (sm : r.evolution.ε n ≤ 1) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖localization 0 R (delta r n t)‖ ≤ t * launchRate d L (R+1) +
      ‖(r.evolution.k n).blend (initialTotal d) - initialTotal d‖ := by
  apply (blend_time (r.evolution.unit n) sm R).trans
  apply add_le_add_left
  rw [initialTotal,add_sub_add_right_eq_sub]
  exact field_time r _ n p ht

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

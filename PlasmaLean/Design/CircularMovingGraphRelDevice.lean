/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelReference
public import PlasmaLean.Design.CircularMovingGraphCutWallFamily
public import PlasmaLean.Design.CircularMovingGraphWallScaleBurn

/-! # One wall for the physical tensor jump and the relativistic measurement test -/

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


open Burn.Operating Bath.Burn
open Bath.Burn.Rel.Kernel

namespace Cuts
open Metric

/-- A fixed core and shell and a prescribed horizon. Every field is
measured with the same cuts and electric projection. The spatial laws are
hypotheses, before construction of any history. -/
def PairTest {a : Preparation} {c : ℝ} (ha : a.Sharp)
    (x : Zone a c 1) (y : Zone a c 0.9) (A O W : Set Space) (R : ℝ) : Prop :=
  ∃ B, Regular B ∧ closure B ⊆ A ∧ ∃ u v M₀ : ℝ, 0 < u ∧ u < v ∧ 20 ≤ M₀ ∧
    ∀ M : ℝ, M₀ ≤ M → ∀ᶠ L : ℝ in atTop, ∃ E U bad k,
      ∃ n : Observes A O W B u v L E U, Tube A O B (R+2) M L bad ∧
      let D := Dilation.back L ⁻¹' W
      let I := Dilation.back L ⁻¹' A
      let J := Dilation.back L ⁻¹' O
      Grid E D k ∧ cthickening R J ⊆ E ∧
      ∀ {ε : ℝ} {Z : Type} (s : Z → State),
        (∀ z, Gauss D 10 ε (s z).charge (s z).field) →
        (∀ z, SpatialData (x.reference ha) (y.reference ha) I J D E bad R M
          (s z).signals (s z).thermal) → ∀ p : Plant, p.Safe →
        ∃ o : Observation U D 10 ε Z, ∀ z,
          o.solves z ∧ o.charge z = (s z).charge ∧ o.field z = (s z).field ∧
          Passed n.cuts (s z).signals (s z).thermal k L (electric U ε (s z).charge)
            (o.history z) ∧ o.kinetics.Matches (o.history z)

theorem Tested.pair {A O W : Set Space} {R : ℝ} (w : Tested A O W R)
    {a : Preparation} {c : ℝ} (ha : a.Sharp) (x : Zone a c 1) (y : Zone a c 0.9) :
    PairTest ha x y A O W R := by
  obtain ⟨B,b,ba,u,v,r,pu,uv,pr,f⟩ := w
  refine ⟨B,b,ba,u,v,r,pu,uv,pr,fun M hm => ?_⟩
  filter_upwards [f M hm] with L m
  obtain ⟨E,U,bad,k,n,tube,grid,sub,h⟩ := m
  refine ⟨E,U,bad,k,n,tube,grid,sub,?_⟩
  intro ε Z s gauss data p safe
  exact h.project (subset_closure.trans n.wall) s
    (fun z => ⟨gauss z,_,_,data z⟩) safe

end Cuts

/-- Equality of magnetic and charged pressure jumps at every surface
point and every reference time. The trace includes the vacuum correction. -/
def Reacting {a : Preparation} {c : ℝ} (x : Zone a c 1) (y : Zone a c 0.9)
    (μ : ℝ) : CoilRequirement := fun v H =>
  (∀ t, ∀ h : t ∈ Retain.I, ∀ r : AnglePoint, ∀ X Y : Space,
    (‖v.G (torusMap v.R v.z r)‖^2-‖v.F (torusMap v.R v.z r)‖^2)*⟪X,Y⟫ =
      2*μ*(x.pascalTensor h X Y-y.pascalTensor h X Y) ∧
    (‖H (torusMap v.S v.w r)+v.correction.Y (torusMap v.S v.w r)‖^2-
      ‖v.G (torusMap v.S v.w r)‖^2)*⟪X,Y⟫ = 2*μ*y.pascalTensor h X Y) ∧
  ∃ g : Geometry, g.Matches (core v.R v.z) (core v.S v.w) ∧
    ∀ L, ∀ pl : 0 < L,
      let G := Dilation.enlarge g L pl
      G.Matches (Dilation.back L ⁻¹' core v.R v.z) (Dilation.back L ⁻¹' core v.S v.w) ∧
      ∀ t ∈ Retain.I,
        (∫ z, v.pressure (x.pascal t) (y.pascal t) (Dilation.back L z)) =
          32*Fusion.keV*G.count 1

theorem AtPressure.reacting {a : Preparation} {c μ : ℝ} (x : Zone a c 1) (y : Zone a c 0.9)
    {K : Set Space} {l : ℝ} {j : Jet K 0} {A B D E : AnglePoint → Space}
    (v : TraceVacuum l j A B D E) (H : Space → Space)
    (m : AtPressure μ 512696.52288 461426.870592 v H) : Reacting x y μ v H := by
  obtain ⟨pl,ctr,⟨Ω,vac,sub,eq⟩,ji,jo⟩ := m
  have ev (p : ↥K) : jetValue j p = H p := by rw [eq,jetValue_vacuum vac sub]
  obtain ⟨g,hg⟩ := matching_geometry v.dom.oi v.dom.oo v.dom.co v.nested ⟨_,ctr⟩
    (fun e => v.dom.co.ne_univ (by rw [e,closure_univ]))
  refine ⟨?_,g,hg,?_⟩
  · intro t h r X Y
    have e := v.trace₄ r
    rw [ev] at e
    change H _ + _ = _ at e
    have jmp {p q : ℝ} {a b : Space}
        (e : ‖b‖^2-‖a‖^2 = 2*(μ*(p-q)/l^2)) :
        ‖l • b‖^2-‖l • a‖^2 = 2*μ*(p-q) := by
      rw [norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,sq_abs,← mul_sub,e]
      field_simp
    rw [v.trace₁,v.trace₂,v.trace₃,e,jmp (ji r),jmp (jo r),x.pascal_tensor h,y.pascal_tensor h,
      x.pressure_constant h,y.pressure_constant h]
    constructor <;> ring
  · intro L h G
    refine ⟨Dilation.enlarge_matches h v.dom.oi.measurableSet v.dom.oo.measurableSet hg,
      fun t ht => ?_⟩
    have w := Dilation.pull_volume h MeasurableSet.univ (v.pressure (x.pascal t) (y.pascal t))
    rw [preimage_univ,setIntegral_univ,setIntegral_univ] at w
    rw [w,v.step_integral,show G.count 1 = L^3*g.count 1 from
      (Dilation.enlarge_counts h g 1).2.2,Geometry.count,hg.innerCount,hg.shellCount,
      x.pressure_constant ht,y.pressure_constant ht,Fusion.keV]
    ring

/-- A single wall for the two ideal interfaces and all the admissible
cross-section coefficients. PairTest is a conditional spatial implication. -/
def ReactiveWall {a : Preparation} (ha : a.Sharp) (μ b : ℝ) : CoilRequirement :=
  fun v H =>
    ∃ i o U V D W Ψ C, ∃ d : WallData v H μ 512696.52288 461426.870592 b i o U V D W Ψ C,
    PlasmaBeta μ 512696.52288 461426.870592 v H ∧ WallLinear.Dynamic d ∧
    (∀ f g X Y, PlasmaMotion i o Ψ f g X Y → ContDiff ℝ 2 X → ContDiff ℝ 2 Y →
      ∃ T Φ, WallPath.PhysicalVariation v H i o W Ψ μ 512696.52288 461426.870592 f g X Y T Φ) ∧
    ∀ {c : ℝ} (x : Zone a c 1) (y : Zone a c 0.9), Reacting x y μ v H ∧
      ∀ R, 0 ≤ R → Cuts.PairTest ha x y (core v.R v.z) (core v.S v.w) W R

/-- The exact radial pair, the small-current equilibrium and the ideal
vessel can be chosen together. Constructing a spatial solution supplying
the uncut field and kinetic data in PairTest is a separate step. -/
theorem coil_reacting (μ τ b : ℝ) (hp : 0 < μ) (pt : 0 < τ) (pb : 0 < b) :
    ∃ a : Preparation, ∃ ha : a.Sharp,
      (∀ c ∈ Icc (52000:ℝ) 52002, ∃ x : Zone a c 1, ∃ y : Zone a c 0.9,
        x.Performance ∧ y.Performance) ∧
      WeakCoilFamily μ 512696.52288 461426.870592 τ (ReactiveWall ha μ b) := by
  obtain ⟨a,ha⟩ := sharp_exists
  refine ⟨a,ha,?_,?_⟩
  · intro c hc
    obtain ⟨x⟩ := a.zone hc (show (1:ℝ) ∈ Icc 0.9 1 by constructor <;> norm_num)
    obtain ⟨y⟩ := a.zone hc (show (0.9:ℝ) ∈ Icc 0.9 1 by constructor <;> norm_num)
    exact ⟨x,y,x.performance,y.performance⟩
  obtain ⟨C,hc,hd⟩ := variational_wall_choice hp (p := 512696.52288) (q := 461426.870592)
    (by norm_num) (by norm_num) pb
  refine coil_weak_select μ _ _ τ hp (by norm_num) (by norm_num) pt hc ?_
  intro i o l U V D K pl r m cp inside
  obtain ⟨E,near,ok⟩ := hd pl r m cp inside
  refine ⟨E,near,?_⟩
  intro j x y A B G F v H e xi yo pr
  obtain ⟨i',o',S,L,M,W,Ψ,J,d,β,dyn,path⟩ := ok v H e xi yo pr
  refine ⟨i',o',S,L,M,W,Ψ,J,d,β,dyn,path,?_⟩
  intro c z w
  exact ⟨AtPressure.reacting z w v H pr,fun _ p => (Cuts.wall_tested d p).pair ha z w⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow

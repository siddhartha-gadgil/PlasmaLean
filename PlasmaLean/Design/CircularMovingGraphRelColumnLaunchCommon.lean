/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGateCommon

/-! # Prescribed common phase and momentum budgets on a controlled winding -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift growth reach)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species
open scoped NNReal RealInnerProductSpace ContDiff

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L M₀ J₀ : ℝ} {p : 0 ≤ T} {P : Parameters}

/-- Enlarging the two bounding boxes leaves the particle launch, charge
neutrality and the Maxwell state unchanged. -/
theorem Initialized.enlarge {M J M' J' Λ d : ℝ} {w : Total} {u : MaxwellGroup.State}
    (i : Initialized v H x y e d M J R Λ w u) (hm : M ≤ M') (hj : J ≤ J') :
    Initialized v H x y e d M' J' R Λ w u :=
  ⟨⟨{ enlarge_start i.1.1 hj with box := i.1.1.box.mono hm },i.1.2⟩,i.2⟩

/-- Launch bounds large enough for any two prescribed thresholds. The
measurement radius and the regularizations are chosen afterwards. -/
def AmpleBurn (x : Rel.Kernel.Zone a c 1) (y : Rel.Kernel.Zone a c 0.9)
    (v : TraceVacuum l j A₀ B₀ D₀ E₀) (H : Space → Space)
    (e T : ℝ) (p : 0 ≤ T) (M₀ J₀ : ℝ) : Prop :=
  ∃ (P : Parameters) (P₀ R N Q : ℝ), M₀ ≤ P.A ∧ J₀ ≤ P₀ ∧
    P.c = c ∧ P.q = 0.01 ∧ 0 < P.A ∧ 0 < P₀ ∧ 0 < R ∧ 0 ≤ N ∧ P₀ ≤ Q ∧
    ∃ d : 0 ≤ P.A+T*N, ∀ F, ∀ g : Rel.Collision.A + 7000 ≤ F,
    let s := Sensors.radial (P.A+T*N) d F g
    ∃ z : Mild.Source (charges e) T (P.loss+shift P) P.A N Q
      (combined P (s.theta a.p) (s.gain a.p P)),
    ∀ Λ, 0 < Λ → ∃ w u₀, Initialized v H x y e 1 P.A P₀ R Λ w u₀ ∧
      ControlledRuns s a.p P z p (H ∘ Dilation.back Λ) (Λ*R) w u₀

theorem AmpleBurn.controlled (z : AmpleBurn x y v H e T p M₀ J₀) :
    ControlledBurn x y v H e T p := by
  obtain ⟨P,P₀,R,N,Q,_,_,b⟩ := z
  exact ⟨P,P₀,R,N,Q,b⟩

/-- Rebuild the reaction and feedback budgets at the enlarged ceiling.
The initial states and the smoothed incident field come from the given
winding and do not depend on the new population cap. -/
theorem ControlledBurn.enlarge (z : ControlledBurn x y v H e T p) (M₀ J₀ : ℝ) :
    AmpleBurn x y v H e T p M₀ J₀ := by
  obtain ⟨B,J,R,_,_,_,_,m,j,r,_,_,_,f⟩ := z.common
  let P : Parameters := ⟨c,0.01,max B.A M₀,x.fit,by norm_num,
    m.le.trans (le_max_left _ _)⟩
  let P₀ := max (max J J₀) (max 215000 reach)
  have hm : B.A ≤ P.A := le_max_left _ _
  have hj : J ≤ P₀ := le_max_of_le_left (le_max_left _ _)
  have hp : 0 < P.A := m.trans_le hm
  obtain ⟨n,hn,bx⟩ := Rel.Kernel.Local.Reaction.shifted_box P
  let N := n + growth a.p P
  have nn : 0 ≤ N := add_nonneg hn (Sensors.growth_nonneg a.p P)
  have d : 0 ≤ P.A+T*N := add_nonneg hp.le (mul_nonneg p nn)
  refine ⟨P,P₀,R,N,P₀,le_max_right _ _,le_max_of_le_left (le_max_right _ _),
    rfl,rfl,hp,j.trans_le hj,r,nn,le_rfl,d,?_⟩
  intro F g
  let s := Sensors.radial (P.A+T*N) d F g
  obtain ⟨_,_,⟨i⟩⟩ := reaction_term P (s.theta a.p) e
  let i' : SourceTerm (charges e) P.loss n 215000 (reaction P (s.theta a.p)) := {
    i with
    growth := hn
    box := fun t _ _ hu => bx (Or.inl rfl) (s.theta a.p) le_rfl t hu
    reach := fun t r hr u hu => Rel.Kernel.Local.Reaction.shifted_radius P u
      (Or.inl rfl) (s.theta a.p) P.loss t r hr hu }
  let a₀ := (i'.add (s.term a.p P e)).source hp T (le_max_right (max J J₀) _)
  refine ⟨a₀,?_⟩
  intro Λ pΛ
  obtain ⟨w,u₀,init,kernels⟩ := f Λ pΛ
  have a₁ := init.enlarge hm hj
  refine ⟨w,u₀,a₁,?_⟩
  intro k
  obtain ⟨D,eq,_⟩ := kernels k
  refine ⟨D,eq,?_⟩
  intro rate h δ pd
  obtain ⟨u,t,burn⟩ := a₀.pulse h masses masses_pos k p D pd
    a₁.1.1 a₁.1.2.1 a₁.1.2.2
  exact ⟨u,t,burn,s.follows_of_pulse a.p P nn le_rfl burn⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnFusionPair

/-! # Six physical reaction slots on a homogeneous packet -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
open Fields MeasureTheory Set Filter Topology Metric Real
open scoped RealInnerProductSpace ContDiff NNReal ENNReal
open Kernel Kernel.Local

variable {a : Preparation} {c N t : ℝ} {z : Zone a c N}
    (D : PacketPath 10 z.deuterons) (T : PacketPath 10 z.tritons)
    {P : Reaction.Parameters} {u : Cell} {f f' g : Space → ℝ}

/-- Nuclear term alone, before the transfer of fast helium into thermal ash. -/
def fusionTest (z : Zone a c N) (i : Fin 6) (g : Space → ℝ) (t : ℝ) :=
  ![z.deuteronSource g t,z.tritonSource g t,0,0,
    z.birthTest (Function.uncurry (outAlpha a.θ)) g t,z.neutralSource g t] i

theorem fusion_test (hc : P.c = c) (hq : P.q = 0.01) (ht : t ∈ Icc (0:ℝ) 10)
    (d : (fun x => u (0,x)) =ᵐ[volume] fun x => N * D.f t x)
    (j : (fun x => u (1,x)) =ᵐ[volume] fun x => N * T.f t x)
    (i : Fin 6) (cg : Continuous g) (sg : HasCompactSupport g) :
    Integrable (fun x =>
      Reaction.physical P (fun y => u (0,y)) (fun y => u (1,y)) (i,x) * g x) ∧
    (∫ x, Reaction.physical P (fun y => u (0,y)) (fun y => u (1,y)) (i,x) * g x) =
      N * fusionTest z i g t := by
  have mf (k : Fin 6) : Measurable (fun x => u (k,x)) :=
    (Lp.stronglyMeasurable u).measurable.comp (measurable_const.prodMk measurable_id)
  obtain ⟨id,it,ed,et⟩ := fusion_loss D T ht d j cg sg
  obtain ⟨ia,ea⟩ := fusion_birth D T heliumChart channels.1 ht d j (mf 0) (mf 1) cg sg
  obtain ⟨in',en⟩ := fusion_birth D T neutronChart channels.2 ht d j (mf 0) (mf 1) cg sg
  obtain ⟨sd,st,sa,sn⟩ := cell_sources z ht cg.measurable
  have h : z.birthTest (Function.uncurry (outAlpha a.θ)) g t =
      cellTest z t (observe alpha g) := by
    unfold Zone.fastSource at sa
    exact sub_left_injective sa
  norm_num at id it ia in' ed et ea en
  fin_cases i <;> norm_num [Reaction.physical,Reaction.place,hc,hq,fusionTest,sd,st,h,sn,
    neg_mul,integral_neg]
  · exact ⟨id,ed⟩
  · exact ⟨it,et⟩
  · exact ⟨ia,ea⟩
  · exact ⟨in',en⟩
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column

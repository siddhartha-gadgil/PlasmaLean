/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMetricEnergy
public import PlasmaLean.Design.CircularMetricFibre

/-! # Metric energy and field direction of the selected analytic potential -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

namespace MetricData
variable {g : MetricData} {t x r : ℝ}

def Trace (g : MetricData) (t x r : ℝ) (G : TiltGraph (g.H t) (g.V t) (1/2) 2 x 0) :=
  ∀ z, let p := G.mom z
       let q := fderiv ℝ G.F z (0,1)
       let v := g.a z*p + g.b z*q
       let w := g.b z*p + g.c z*q
       g.energy z p q = g.level t z ∧ r ≤ w ∧ fderiv ℝ G.A z (v,w) = x*w

theorem trace (hc : ∀ z, 0 < g.c z) (hr : 0 < r)
    (G : TiltGraph (g.H t) (g.V t) (1/2) 2 x 0)
    (inside : ∀ z, (z,G.mom z) ∈ g.safe t r) : g.Trace t x r G := by
  intro z
  have bd : r^2 ≤ g.disc t z (G.mom z) := inside z
  have hd : 0 < g.disc t z (G.mom z) := lt_of_lt_of_le (by positivity) bd
  obtain ⟨en,w,v⟩ := g.energy_branch (hc z) hd
  have lo : r ≤ g.root t z (G.mom z) := by
    rw [root,← Real.sqrt_sq hr.le]
    exact Real.sqrt_le_sqrt bd
  have hj : fderiv ℝ G.F z (0,1) = -g.H t z (G.mom z) := G.hj z
  dsimp only
  rw [hj,v,w]
  refine ⟨en,lo,?_⟩
  let W := g.root t z (G.mom z)
  let V := g.V t z (G.mom z)
  have eq : (W*V,W) = (W*V) • ((1,0) : ℝ × ℝ) + W • ((0,1) : ℝ × ℝ) := by
    ext <;> simp
  change fderiv ℝ G.A z (W*V,W) = x*W
  rw [eq,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  refine Eq.trans ?_ (congrArg (fun a => a*W) (G.flow z))
  change W*V*_ + W*_ = (_ + V*_)*W
  ring

end MetricData

end PlasmaLean.Circular.CoilControl.Newton

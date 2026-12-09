-- evolve: parents = gen-000/oblique, gen-000/axes
-- evolve: strategy = control with unmatched radius
def candidate : List FlowMode := [⟨1, 2, 1⟩, ⟨2, 1, 1⟩, ⟨0, 5, 1⟩]
theorem feasible : modeListOK candidate = true := by rfl
theorem defect_value : coeffDefect candidate = 600 := by rfl
theorem score_value : modeScore candidate = 0 := by rfl

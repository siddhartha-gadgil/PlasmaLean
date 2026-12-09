-- evolve: parents =
-- evolve: strategy = quarter turn
def candidate : List FlowMode := [⟨1, 1, 1⟩, ⟨1, -1, 1⟩]
theorem feasible : modeListOK candidate = true := by rfl
theorem defect_value : coeffDefect candidate = 0 := by rfl
theorem score_value : modeScore candidate = 200 := by rfl

module

public import SpectralRegularisation.Implementation.BrentKungModularPowerCallsWork
public import SpectralRegularisation.Implementation.BrentKungModularPowerSemanticsWork

@[expose] public section

noncomputable section
namespace NLABrentKungModularPowerData
open DeterministicSpectralRegularisation NLAPolynomialDegree
 NLABrentKungModularPowerProgram

def workBase (e B : ℕ) : ℕ := B+6*e
def workspaceEnd (radix e B : ℕ) : ℕ :=
 NLABrentKungModularProductProgram.workspaceEnd radix e (workBase e B)

structure Inputs (e exponent pbase mbase B : ℕ) (s : MachineState) : Prop where
 degree : s.indices 22000=e
 exponentValue : s.indices 22001=exponent
 source : s.indices 22002=pbase
 modulus : s.indices 22003=mbase
 arena : s.indices 22004=B

structure Cache (radix e exponent pbase mbase B n : ℕ) (s : MachineState) : Prop
 extends Inputs e exponent pbase mbase B s where
 one : s.indices 22010=1
 words : s.indices 22012=2*e
 accumulator : s.indices 22013=B
 base : s.indices 22014=B+2*e
 temporary : s.indices 22015=B+4*e
 work : s.indices 22016=workBase e B
 remaining : s.indices 22017=n
 workEnd : s.indices 22018=workspaceEnd radix e B

structure Invariant (radix e exponent pbase mbase B n : ℕ)
 (M acc basePoly : Polynomial ℂ) (original s : MachineState) : Prop
 extends Cache radix e exponent pbase mbase B n s where
 zero : s.indices 7=0
 accumulatorDegree : acc.degree < (e : WithBot ℕ)
 baseDegree : basePoly.degree < (e : WithBot ℕ)
 accumulatorWords : ∀ i<e,readComplex s.memory B i=acc.coeff i
 baseWords : ∀ i<e,readComplex s.memory (B+2*e) i=basePoly.coeff i
 modulusWords : ∀ i<e+1,readComplex s.memory mbase i=M.coeff i
 memoryFrame : ∀ x,(x<B ∨ workspaceEnd radix e B≤x) → s.memory x=original.memory x
 indexFrame : ∀ r,22052≤r → s.indices r=original.indices r
 realFrame : ∀ r,32≤r → s.registers r=original.registers r

theorem inputs_of_frame (e exponent pbase mbase B : ℕ) (s t : MachineState)
 (h : Inputs e exponent pbase mbase B s)
 (hFrame : ∀ r,22000≤r → r≤22004 → t.indices r=s.indices r) :
 Inputs e exponent pbase mbase B t := by
 exact ⟨(hFrame 22000 (by decide) (by decide)).trans h.degree,
   (hFrame 22001 (by decide) (by decide)).trans h.exponentValue,
   (hFrame 22002 (by decide) (by decide)).trans h.source,
   (hFrame 22003 (by decide) (by decide)).trans h.modulus,
   (hFrame 22004 (by decide) (by decide)).trans h.arena⟩

theorem cache_of_frame (radix e exponent pbase mbase B n : ℕ) (s t : MachineState)
 (h : Cache radix e exponent pbase mbase B n s)
 (hFrame : ∀ r,22000≤r → r≤22018 → t.indices r=s.indices r) :
 Cache radix e exponent pbase mbase B n t := by
 exact ⟨inputs_of_frame _ _ _ _ _ s t h.toInputs (fun r hlo hhi => hFrame r hlo (by omega)),
   (hFrame 22010 (by decide) (by decide)).trans h.one,
   (hFrame 22012 (by decide) (by decide)).trans h.words,
   (hFrame 22013 (by decide) (by decide)).trans h.accumulator,
   (hFrame 22014 (by decide) (by decide)).trans h.base,
   (hFrame 22015 (by decide) (by decide)).trans h.temporary,
   (hFrame 22016 (by decide) (by decide)).trans h.work,
   (hFrame 22017 (by decide) (by decide)).trans h.remaining,
   (hFrame 22018 (by decide) (by decide)).trans h.workEnd⟩

theorem buffer_spans (e B : ℕ) :
 B+2*e≤B+2*e ∧ B+2*e+2*e≤B+4*e ∧
 B+4*e+2*e=workBase e B := by
 dsimp [workBase]
 omega

theorem work_le_end (radix e B : ℕ) : workBase e B≤workspaceEnd radix e B :=
 Nat.le_add_right _ _

theorem temp_word_outside_sources (e B i : ℕ) (hi : i<e) :
 B+2*i<B+4*e ∧ B+2*i+1<B+4*e ∧
 B+2*e+2*i<B+4*e ∧ B+2*e+2*i+1<B+4*e := by omega

theorem original_word_below_arena (count source B i : ℕ)
 (hSource : source+2*count≤B) (hi : i<count) :
 source+2*i<B ∧ source+2*i+1<B := by omega

theorem outside_arena (radix e B x : ℕ) (hx : x<B ∨ workspaceEnd radix e B≤x) :
 (x<B+4*e ∨ B+4*e+2*e≤x) ∧
 (x<workBase e B ∨ NLABrentKungModularProductProgram.workspaceEnd radix e (workBase e B)≤x) := by
 have hEnd := work_le_end radix e B
 dsimp [workBase,workspaceEnd] at *
 omega

end NLABrentKungModularPowerData

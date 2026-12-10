module

public import SpectralRegularisation.Implementation.BrentKungDiscriminantProductCallsWork

@[expose] public section
noncomputable section
set_option maxRecDepth 10000
namespace NLABrentKungDiscriminantProductLayout
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAExternalUniformMatrixBackend
  NLABrentKungDiscriminantProgram NLABrentKungDiscriminantSetup

def paddingCount (a b : ℕ) : ℕ := a+2*b+1
def scratchWords (power count : ℕ) : ℕ := 67*(2^power)*count
def squareEnd (power count base : ℕ) : ℕ := base+8*count+scratchWords power count
def productEnd (power count base : ℕ) : ℕ := squareEnd power count base+6*count+scratchWords power count

/-- The product arena is computed from the two returned counts/fronts.
Every field names an actual runtime register, rather than an allocation input. -/
structure Layout (power a b abase bbase base : ℕ) (s : MachineState) : Prop where
 aCount : s.indices 34510=a
 aBase : s.indices 34511=abase
 bCount : s.indices 34513=b
 bBase : s.indices 34514=bbase
 baseValue : s.indices 34515=base
 count : s.indices 34516=paddingCount a b
 twice : s.indices 34517=2*paddingCount a b
 four : s.indices 34518=4*paddingCount a b
 scratch : s.indices 34519=scratchWords power (paddingCount a b)
 squarePad : s.indices 34520=base
 firstPad : s.indices 34521=base+2*paddingCount a b
 squareOutput : s.indices 34522=base+4*paddingCount a b
 squareFront : s.indices 34523=squareEnd power (paddingCount a b) base
 squareRepad : s.indices 34524=squareEnd power (paddingCount a b) base
 output : s.indices 34525=squareEnd power (paddingCount a b) base+2*paddingCount a b
 front : s.indices 34526=productEnd power (paddingCount a b) base
 zero : s.indices 34527=0
 one : s.indices 34528=1

theorem layout_values (backend : UniformBackend) (power a b abase bbase base : ℕ)
 (s : MachineState) (hA : s.indices 34510=a) (hABase : s.indices 34511=abase)
 (hB : s.indices 0=b) (hBBase : s.indices 16=bbase) (hFront : s.indices 17=base) :
 let t:=prepared backend power 9 10 (productLayoutAssignments power) s
 Layout power a b abase bbase base t ∧
 t.indices 0=paddingCount a b ∧ t.indices 1=b ∧ t.indices 16=bbase ∧ t.indices 17=base := by
 dsimp only
 constructor
 · constructor <;> simp [prepared,callResult,NLAToomDFSController.jumpState,relocateState,
     productLayoutAssignments,run,applyAssignment,value,destination,hA,hABase,hB,hBBase,hFront,
     paddingCount,scratchWords,squareEnd,productEnd] <;> omega
 · simp [prepared,callResult,NLAToomDFSController.jumpState,relocateState,
     productLayoutAssignments,run,applyAssignment,value,destination,hA,hABase,hB,hBBase,hFront,paddingCount]

theorem layout_of_frame (power a b abase bbase base : ℕ) (s t : MachineState)
 (h : Layout power a b abase bbase base s)
 (frame : ∀ r,34510≤r → r≤34528 → t.indices r=s.indices r) : Layout power a b abase bbase base t :=
 ⟨(frame _ (by decide) (by decide)).trans h.aCount,
  (frame _ (by decide) (by decide)).trans h.aBase,
  (frame _ (by decide) (by decide)).trans h.bCount,
  (frame _ (by decide) (by decide)).trans h.bBase,
  (frame _ (by decide) (by decide)).trans h.baseValue,
  (frame _ (by decide) (by decide)).trans h.count,
  (frame _ (by decide) (by decide)).trans h.twice,
  (frame _ (by decide) (by decide)).trans h.four,
  (frame _ (by decide) (by decide)).trans h.scratch,
  (frame _ (by decide) (by decide)).trans h.squarePad,
  (frame _ (by decide) (by decide)).trans h.firstPad,
  (frame _ (by decide) (by decide)).trans h.squareOutput,
  (frame _ (by decide) (by decide)).trans h.squareFront,
  (frame _ (by decide) (by decide)).trans h.squareRepad,
  (frame _ (by decide) (by decide)).trans h.output,
  (frame _ (by decide) (by decide)).trans h.front,
  (frame _ (by decide) (by decide)).trans h.zero,
  (frame _ (by decide) (by decide)).trans h.one⟩

theorem square_values (backend : UniformBackend) (power a b abase bbase base : ℕ)
 (s : MachineState) (h : Layout power a b abase bbase base s) :
 let t:=prepared backend power 11 12 squareAssignments s
 t.indices 0=paddingCount a b ∧ t.indices 15=base ∧ t.indices 16=base ∧
 t.indices 17=base+4*paddingCount a b ∧ t.indices 18=base+8*paddingCount a b := by
 simp [prepared,callResult,NLAToomDFSController.jumpState,relocateState,squareAssignments,
   run,applyAssignment,value,destination,h.count,h.zero,h.squarePad,h.squareOutput,h.four]
 <;> omega

theorem first_pad_values (backend : UniformBackend) (power a b abase bbase base : ℕ)
 (s : MachineState) (h : Layout power a b abase bbase base s) :
 let t:=prepared backend power 13 14 firstPadAssignments s
 t.indices 0=paddingCount a b ∧ t.indices 1=a ∧ t.indices 16=abase ∧
 t.indices 17=base+2*paddingCount a b := by
 simp [prepared,callResult,NLAToomDFSController.jumpState,relocateState,firstPadAssignments,
   run,applyAssignment,value,destination,h.count,h.zero,h.aCount,h.aBase,h.firstPad]

theorem square_pad_values (backend : UniformBackend) (power a b abase bbase base : ℕ)
 (s : MachineState) (h : Layout power a b abase bbase base s) :
 let t:=prepared backend power 15 16 squarePadAssignments s
 t.indices 0=paddingCount a b ∧ t.indices 1=paddingCount a b ∧
 t.indices 16=base+4*paddingCount a b ∧ t.indices 17=squareEnd power (paddingCount a b) base := by
 simp [prepared,callResult,NLAToomDFSController.jumpState,relocateState,squarePadAssignments,
   run,applyAssignment,value,destination,h.count,h.zero,h.squareOutput,h.squareRepad]

theorem product_values (backend : UniformBackend) (power a b abase bbase base : ℕ)
 (s : MachineState) (h : Layout power a b abase bbase base s) :
 let t:=prepared backend power 17 18 productAssignments s
 t.indices 0=paddingCount a b ∧ t.indices 15=base+2*paddingCount a b ∧
 t.indices 16=squareEnd power (paddingCount a b) base ∧
 t.indices 17=squareEnd power (paddingCount a b) base+2*paddingCount a b ∧
 t.indices 18=squareEnd power (paddingCount a b) base+6*paddingCount a b := by
 simp [prepared,callResult,NLAToomDFSController.jumpState,relocateState,productAssignments,
   run,applyAssignment,value,destination,h.count,h.zero,h.firstPad,h.squareRepad,h.output,h.four]
 <;> omega

theorem return_values (backend : UniformBackend) (power a b abase bbase base : ℕ)
 (s : MachineState) (h : Layout power a b abase bbase base s) :
 let t:=prepared backend power 19 20 returnAssignments s
 t.indices 0=2*paddingCount a b-1 ∧
 t.indices 16=squareEnd power (paddingCount a b) base+2*paddingCount a b ∧
 t.indices 17=productEnd power (paddingCount a b) base := by
 simp [prepared,callResult,NLAToomDFSController.jumpState,relocateState,returnAssignments,
   run,applyAssignment,value,destination,h.twice,h.zero,h.one,h.output,h.front]

end NLABrentKungDiscriminantProductLayout

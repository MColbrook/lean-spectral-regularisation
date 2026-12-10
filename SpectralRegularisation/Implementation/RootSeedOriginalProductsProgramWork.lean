module

public import SpectralRegularisation.Implementation.RootSeedOrdinaryMatrixProductWork
public import SpectralRegularisation.Implementation.RootChargedChainEndpointWork

@[expose] public section

/-! One fixed six-product suffix for the actual original-coordinate seed.
Nat102000..102999 is reserved; all seven source matrices precede frontier31.
The outputs are X91084, Y91085, B91086 and the new live frontier91087.
The direct cubic ordinary-word multiplication kernel is reused unchanged. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedOriginalProductsProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler

def savedIndices : List ℕ := [0,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,4500]

def cacheRegister (i : ℕ) : ℕ := if i=4500 then 102045 else 102000+i

def saveAssignments : List Assignment := [.literal 102090 0,.literal 102091 2] ++
  savedIndices.map (fun i => .add (cacheRegister i) i 102090)

def storageAssignments : List Assignment := [
  .mul 102100 102000 102000,.mul 102101 102100 102091,
  .add 102110 102031 102090,.add 102111 102110 102101,
  .add 102112 102111 102101,.add 102113 102112 102101,
  .add 102114 102113 102101,.add 102115 102114 102101,
  .add 102116 102115 102101]

def productArguments (left right output : ℕ) : List Assignment := [
  .add 47000 102000 102090,.add 47001 102000 102090,
  .add 47002 left 102090,.add 47003 right 102090,.add 47004 output 102090]

def productSources (left right output : ℕ) : List Program :=
  [program (productArguments left right output),NLAOrdinaryRectangularProductProgram.matrixProgram]

def products : List (ℕ × ℕ × ℕ) := [
  (102018,91063,102110),(102110,91082,102111),(91064,102017,102112),
  (91083,102112,102113),(102110,91080,102114),(102114,102112,102115)]

def restoreAssignments : List Assignment :=
  savedIndices.map (fun i => .add i (cacheRegister i) 102090) ++ [
    .add 31 102116 102090,.add 91084 102111 102090,.add 91085 102113 102090,
    .add 91086 102115 102090,.add 91087 102116 102090]

def sources : List Program := [program saveAssignments,program storageAssignments] ++
  products.flatMap (fun p => productSources p.1 p.2.1 p.2.2) ++ [program restoreAssignments]

def size : ℕ := (sources.map List.length).sum

def originalProductsProgram : Program := chainCode sources 0 size ++ [.halt]

theorem assignment_lengths : saveAssignments.length=25 ∧ storageAssignments.length=9 ∧
    restoreAssignments.length=28 ∧ ∀ l r o,(productArguments l r o).length=5 := by
  refine ⟨by decide,by decide,by decide,?_⟩
  intro l r o
  rfl

theorem saved_cache (s : MachineState) (i : ℕ) (hi : i∈savedIndices) :
    (run saveAssignments s).indices (cacheRegister i)=s.indices i := by
  simp only [savedIndices,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [saveAssignments,savedIndices,cacheRegister,run,applyAssignment,destination,value]

theorem saved_constants (s : MachineState) :
    (run saveAssignments s).indices 102090=0 ∧ (run saveAssignments s).indices 102091=2 := by
  simp [saveAssignments,savedIndices,cacheRegister,run,applyAssignment,destination,value]

theorem save_index_frame (s : MachineState) (i : ℕ) (hi : i < 102000 ∨ 103000 ≤ i) :
    (run saveAssignments s).indices i=s.indices i := by
  have hw : ∀ a,a∈saveAssignments → 102000 ≤ destination a ∧ destination a < 103000 := by decide
  apply run_index_outside
  intro a ha he
  have h := hw a ha
  omega

theorem storage_values (s : MachineState) (n base : ℕ)
    (hn : s.indices 102000=n) (hb : s.indices 102031=base)
    (hz : s.indices 102090=0) (ht : s.indices 102091=2) :
    let f := run storageAssignments s
    f.indices 102110=base ∧ f.indices 102111=base+2*(n*n) ∧
      f.indices 102112=base+4*(n*n) ∧ f.indices 102113=base+6*(n*n) ∧
      f.indices 102114=base+8*(n*n) ∧ f.indices 102115=base+10*(n*n) ∧
      f.indices 102116=base+12*(n*n) := by
  simp [storageAssignments,run,applyAssignment,destination,value,hn,hb,hz,ht]
  all_goals ring_nf
  all_goals simp

theorem storage_index_frame (s : MachineState) (i : ℕ) (hi : i < 102100 ∨ 102117 ≤ i) :
    (run storageAssignments s).indices i=s.indices i := by
  have hw : ∀ a,a∈storageAssignments → 102100 ≤ destination a ∧ destination a < 102117 := by decide
  apply run_index_outside
  intro a ha he
  have h := hw a ha
  omega

theorem product_arguments (s : MachineState) (left right output : ℕ) (hz : s.indices 102090=0)
    (hl : 47200 ≤ left) (hr : 47200 ≤ right) (ho : 47200 ≤ output) :
    let f := run (productArguments left right output) s
    f.indices 47000=s.indices 102000 ∧ f.indices 47001=s.indices 102000 ∧
      f.indices 47002=s.indices left ∧ f.indices 47003=s.indices right ∧ f.indices 47004=s.indices output := by
  simp [productArguments,run,applyAssignment,destination,value,hz,
    show left≠47000 by omega,show left≠47001 by omega,
    show right≠47000 by omega,show right≠47001 by omega,show right≠47002 by omega,
    show output≠47000 by omega,show output≠47001 by omega,
    show output≠47002 by omega,show output≠47003 by omega]

theorem product_index_frame (s : MachineState) (left right output i : ℕ) (hi : 47005 ≤ i) :
    (run (productArguments left right output) s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha he
  simp only [productArguments,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl <;> simp only [destination] at he <;> omega

theorem compiled_length : (chainCode sources 0 size).length=size := chainCode_length sources 0 size

theorem chain_executes {initial final : MachineState} {ticks : ℕ}
    (h : ChainExecution sources initial ticks final) (hp : initial.pc=0) :
    execute originalProductsProgram ticks initial=some {final with pc:=size} :=
  NLARootChargedChainEndpoint.chain_executes sources size (by
    change (program saveAssignments :: _)≠[]
    exact List.cons_ne_nil _ _) initial final ticks hp h

theorem program_halted (s : MachineState) (hp : s.pc=size) : Halted originalProductsProgram s := by
  change (chainCode sources 0 size ++ [.halt])[s.pc]?=some .halt
  rw [hp]
  simpa only [List.append_nil,compiled_length] using instruction_at_prefix (chainCode sources 0 size) [] .halt

end NLARootSeedOriginalProductsProgram
end

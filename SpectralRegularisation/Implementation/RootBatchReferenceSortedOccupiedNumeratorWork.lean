module

public import SpectralRegularisation.Implementation.RootBatchReferenceSortedNumeratorBlockWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortedDirectoryFiveFieldsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.PrecisionGroups
  NLARootBatch.OccupiedGroups NLARootIndividualReference NLARootBatch.ReferencePrecision NLABalancedRecoveryStageSequence

def occupiedNumeratorProgram (left : Bool):=sequenceProgram loadGroupDirectory (gatherNumeratorBlock left)

def directoryReadPrice {n : ℕ} (level : Fin n→ℕ) (g : Fin (groupCount level)) : ℕ :=
  110+11*(Nat.clog 2 (runStart level g+1)+Nat.clog 2 (groupSize level g+1)+
    Nat.clog 2 (2^groupLevel level g+1)+Nat.clog 2 (height level g+1)+Nat.clog 2 (groupLevel level g+1))

/-- The actual five words of one occupied group select every original row
and pole. No run boundaries, coefficient table or externally decoded source
labels are needed by the machine. -/
theorem occupied_numerator_block {n r l F G : ℕ} {D : SourceData n r l}
    (left : Bool) (levels : Fin n→ℕ) (g : Fin (groupCount (orderedLevel levels)))
    (s : MachineState) (pc : s.pc=0) (dim : s.indices 178100=n) (current : s.indices 181220=g.val)
    (row : StoredRun (orderedLevel levels) (s.indices 180013) g s.memory)
    (view : SourceView n levels D.X₀ D.W₀ D.eigenvals F s) (inputs : NumeratorInputs D G s)
    (fresh : G≤s.indices 31) :
    let lev:=orderedLevel levels
    let start:=runStart lev g
    let count:=groupSize lev g
    let matrix:=s.indices 31
    let poles:=matrix+2*(count*numeratorWidth left r l)
    ∃ t f, execute (occupiedNumeratorProgram left) t s=some f ∧ Halted (occupiedNumeratorProgram left) f ∧
      NumeratorRows left D levels start count matrix poles f.memory ∧
      (∀ x, x<matrix → f.memory x=s.memory x) ∧
      f.indices 181230=matrix ∧ f.indices 181231=poles ∧ f.indices 31=poles+2*count ∧
      f.indices 133022=count ∧ f.indices 132702=2^groupLevel lev g ∧
      SourceView n levels D.X₀ D.W₀ D.eigenvals F f ∧ NumeratorInputs D G f ∧
      t≤15+directoryReadPrice lev g+∑ j∈Finset.range count,rowPriceAt D left levels (start+j) := by
  intro lev start count matrix poles
  obtain ⟨u,a,ea,ha,_,first,size,bit,stop,_,mem,ports,_,price⟩:=read_occupied_directory lev g s pc current row
  let c:MachineState:={a with pc:=0}
  have top : c.indices 31=matrix:=ports _ (by decide) (by decide)
  have vc : SourceView n levels D.X₀ D.W₀ D.eigenvals F c := by
    apply view.transport (g:=c) (by rw [top];exact view.live) (fun x _=>congrFun mem x)
    intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl <;> exact ports _ (by decide) (by decide)
  have rc : NumeratorInputs D G c := by
    apply inputs.transport (g:=c) (fun x _=>congrFun mem x)
    intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl <;> exact ports _ (by decide) (by decide)
  have h : height lev g=start+count:=height_run_start_size .. 
  have limit : start+count≤n:=h ▸ height_le_dimension lev g
  obtain ⟨v,f,ef,hf,wds,mf,mat,node,f31,vf,rf,clock⟩:=gather_numerator_block left c rfl
    ((ports _ (by decide) (by decide)).trans dim) first size (stop.trans h) vc rc (top ▸ fresh) limit
  have keeps (k : ℕ) (hk : k=133022 ∨ k=132702) : f.indices k=c.indices k := by
    have st : programKeepsIndex (gatherNumeratorBlock left) k := by
      rcases hk with rfl|rfl <;> cases left <;> unfold programKeepsIndex <;> decide +kernel
    exact execute_keeps_index _ _ _ _ _ st ef
  rw [top] at wds mf mat node f31
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ ea ha ef,halted_sequence _ _ _ hf,wds,
    fun x hx=>(mf x hx).trans (congrFun mem x),mat,node,f31,(keeps _ (Or.inl rfl)).trans size,
    (keeps _ (Or.inr rfl)).trans bit,?_,?_,?_⟩
  · exact vf.transport vf.live (fun _ _=>rfl) (fun _ _=>rfl)
  · exact rf.transport (fun _ _=>rfl) (fun _ _=>rfl)
  · change u≤directoryReadPrice lev g at price
    change v≤14+∑ j∈Finset.range count,rowPriceAt D left levels (start+j) at clock
    omega
end NLARootBatch.ReferenceTransport
end

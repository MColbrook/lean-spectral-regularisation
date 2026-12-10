module

public import SpectralRegularisation.Implementation.RootAssemblyMomentGramCacheResidentWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentGramCacheAdjointWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLARootBatch.Packed NLANodewiseQuotient

/-- The untouched factor and resident planes precede the reserved contiguous Gram matrix. Every completed product lives at a known stride after that reservation. -/
structure GramTrail (n b cache scratch ptr k:ℕ) (R:ℕ→ℕ→ℂ) (snapshot s:MachineState):Prop where
  resident:GramResident n b cache R s
  rank:s.indices 178101=k
  dim:s.indices 178100=n
  nword:s.indices 186200=n
  source:s.indices 186201=ptr
  dense:s.indices 186215=cache
  scratchWord:s.indices 186214=scratch
  frontier:s.indices 31=scratch+10*n*k
  prefixMemory:∀ x,x<cache → s.memory x=snapshot.memory x
  previous:∀ j<k,∀ i<n,‖complexWord s.memory (scratch+10*n*j+8*n+2*i)-gramEntry R n i j‖≤16*rowTolerance n b
  saved:∀ i:ℕ, 186000 ≤ i → i < 186128 → s.indices i=snapshot.indices i ∧ s.registers i=snapshot.registers i

def reserveGramArgs:List Assignment:=[.literal 186209 0,.literal 186208 2,
  .add 178100 186200 186209,.literal 178101 0,.add 186215 31 186209,
  .mul 186204 186200 186200,.mul 186204 186204 186208,.add 31 31 186204,.add 186214 31 186209]

theorem reserve_gram_cache {n b ptr:ℕ} {R:ℕ→ℕ→ℂ} (s:MachineState) (pc:s.pc=0)
    (resident:GramResident n b (s.indices 31) R s) (dim:s.indices 186200=n) (src:s.indices 186201=ptr):
    ∃ f,execute (program reserveGramArgs) 9 s=some f ∧ Halted (program reserveGramArgs) f ∧
      GramTrail n b (s.indices 31) (s.indices 31+2*(n*n)) ptr 0 R s f:=by
  let f:=run reserveGramArgs s
  obtain ⟨ex,halt,_⟩:=program_correct reserveGramArgs s pc
  have ports:f.indices 178101=0 ∧ f.indices 178100=n ∧ f.indices 186215=s.indices 31 ∧
      f.indices 31=s.indices 31+2*(n*n) ∧ f.indices 186214=s.indices 31+2*(n*n):=by
    simp [f,run,reserveGramArgs,applyAssignment,destination,value,dim,Nat.mul_comm]
  obtain ⟨rk,N,base,ft,sc⟩:=ports
  have ix(i:ℕ)(out:i∉reserveGramArgs.map destination):f.indices i=s.indices i:=by
    apply run_index_outside;intro z hz hz';exact out (List.mem_map.mpr ⟨z,hz,hz'.symm⟩)
  have fm:f.memory=s.memory:=run_memory _ _
  have fr:f.registers=s.registers:=run_reals _ _
  refine ⟨f,ex,halt,⟨resident.move (by rw [ft];omega) (fun i _=>congrFun fm i) ?_ (fun i _=>congrFun fr i),rk,N,
    (ix _ (by decide)).trans dim,(ix _ (by decide)).trans src,base,sc,by simpa using ft,
    fun i _=>congrFun fm i,by intro j hj;omega,?_⟩⟩
  · intro i h;apply ix;simp [gramNatPorts,reserveGramArgs,destination] at h ⊢;omega
  · intro i lo hi;exact ⟨ix i (by simp [reserveGramArgs,destination];omega),congrFun fr i⟩

theorem GramTrail.pc {n b cache scratch ptr k:ℕ} {R:ℕ→ℕ→ℂ} {a s:MachineState}
    (h:GramTrail n b cache scratch ptr k R a s) (q:ℕ):GramTrail n b cache scratch ptr k R a {s with pc:=q}:=by
  exact ⟨h.resident.move h.resident.live (fun _ _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl),
    h.rank,h.dim,h.nword,h.source,h.dense,h.scratchWord,h.frontier,h.prefixMemory,h.previous,h.saved⟩
end NLARootBatch.MomentConstruction
end

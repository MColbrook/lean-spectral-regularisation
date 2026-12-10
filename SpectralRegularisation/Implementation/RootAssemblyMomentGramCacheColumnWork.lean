module

public import SpectralRegularisation.Implementation.RootAssemblyMomentGramCacheFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLARootBatch.Packed NLANodewiseQuotient

def gramVectorArgs:List Assignment:=[.literal 186208 2,.mul 186204 178101 186200,
  .mul 186204 186204 186208,.add 132790 186201 186204]
def gramAdvance:List Assignment:=[.literal 186209 1,.add 178101 178101 186209]
def gramColumnBody:=sequenceProgram (program gramVectorArgs) (sequenceProgram residentMomentProduct (program gramAdvance))
def gramColumnPrice (n b:ℕ):ℕ:=4*(n*(7*(26*b)+37)+n*(7*(26*b)+27)+34)+30*n+33

/-- Read the next original column, multiply by the same two physical packed adjoint planes and advance the real loop counter. -/
theorem measured_gram_column {n b j cut ptr:ℕ} {R:ℕ→ℕ→ℂ}
    (s:MachineState) (pc:s.pc=0) (resident:GramResident n b cut R s)
    (rank:s.indices 178101=j) (dim:s.indices 186200=n) (source:s.indices 186201=ptr)
    (hj:j<n) (live:ptr+2*(n*n)≤cut)
    (input:∀ i<n,NLAPolynomialDegree.readComplex s.memory ptr (j*n+i)=R i j)
    (bound:∀ i<n,‖R i j‖≤4):
    ∃ t f,execute gramColumnBody t s=some f ∧ Halted gramColumnBody f ∧ t≤gramColumnPrice n b ∧
      GramResident n b cut R f ∧ f.indices 178101=j+1 ∧ f.indices 31=s.indices 31+10*n ∧
      (∀ i<n,‖complexWord f.memory (s.indices 31+8*n+2*i)-gramEntry R n i j‖≤16*rowTolerance n b) ∧
      (∀ x,x<s.indices 31 → f.memory x=s.memory x) ∧
      (∀ i : ℕ, 178000 ≤ i → i∉[178101,184100,184101,184102,184103,186204,186208,186209] → f.indices i=s.indices i) ∧
      (∀ i : ℕ, 178000 ≤ i → f.registers i=s.registers i):=by
  let a:=run gramVectorArgs s
  let c:MachineState:={a with pc:=0}
  have ix(i:ℕ)(h:i∉gramVectorArgs.map destination):c.indices i=s.indices i:=by
    change (run gramVectorArgs s).indices i=s.indices i
    apply run_index_outside;intro z hz hz';exact h (List.mem_map.mpr ⟨z,hz,hz'.symm⟩)
  have top:c.indices 31=s.indices 31:=ix _ (by decide)
  have mem:c.memory=s.memory:=run_memory _ _
  have residentC:GramResident n b cut R c:=resident.move (top ▸ resident.live) (fun x _=>congrFun mem x)
    (fun i h=>ix i (by simp [gramNatPorts,gramVectorArgs,destination] at h ⊢; omega)) (fun _ _=>congrFun (run_reals gramVectorArgs s) _)
  have addr:c.indices 132790=ptr+2*(j*n):=by
    simp [c,a,run,gramVectorArgs,applyAssignment,destination,value,rank,dim,source,Nat.mul_comm]
  have words (i:ℕ) (hi:i<n):complexWord c.memory (c.indices 132790+2*i)=R i j:=by
    rw [addr,mem]
    have ar:ptr+2*(j*n)+2*i=ptr+2*(j*n+i):=by ring
    rw [ar];exact input i hi
  have span:c.indices 132790+2*n≤c.indices 31:=by
    have hi:=Nat.mul_le_mul_right n hj;rw [Nat.succ_mul] at hi
    rw [top,addr];have:=resident.live;omega
  have amp(i:ℕ)(hi:i<n):‖complexWord c.memory (c.indices 132790+2*i)‖≤16*(n:ℝ)*groupScale b:=by
    rw [words i hi]
    have n2:(2:ℝ)≤n:=by exact_mod_cast resident.active.positive
    have one:(1:ℝ)≤groupScale b:=by
      unfold groupScale
      exact_mod_cast Nat.one_le_pow _ _ (by decide : 0<2)
    apply (bound i hi).trans;nlinarith
  obtain ⟨u,g,ex,hg,cost,ptrOut,topOut,errs,old⟩:=resident_moment_product c rfl residentC.active span amp
  obtain ⟨indexed,real,upper,ureg⟩:=gram_product_frame rfl residentC.active span amp ex hg
  let d:MachineState:={g with pc:=0}
  let y:=run gramAdvance d
  obtain ⟨last,hy,_⟩:=program_correct gramAdvance d rfl
  obtain ⟨first,hf,_⟩:=program_correct gramVectorArgs s pc
  let endState:=relocateState (program gramVectorArgs).length (relocateState residentMomentProduct.length y)
  have fin(i:ℕ)(h:i∉gramAdvance.map destination):endState.indices i=g.indices i:=by
    change (run gramAdvance d).indices i=g.indices i
    apply run_index_outside;intro z hz hz';exact h (List.mem_map.mpr ⟨z,hz,hz'.symm⟩)
  have er:endState.registers=g.registers:=run_reals gramAdvance d
  have em:endState.memory=g.memory:=run_memory gramAdvance d
  have topE:endState.indices 31=s.indices 31+10*n:=by
    calc _=g.indices 31:=fin _ (by decide)
         _=_:=by rw [topOut,top];omega
  have frame(x:ℕ)(hx:x<s.indices 31):endState.memory x=s.memory x:=(congrFun em x).trans
    ((old x (top ▸ hx)).trans (congrFun mem x))
  have keep(i:ℕ)(h : 178000 ≤ i)(kept:i∉[178101,184100,184101,184102,184103,186204,186208,186209]):endState.indices i=s.indices i:=by
    apply (fin i (by simp [gramAdvance,destination] at kept ⊢;omega)).trans
    apply (upper i h (by simp at kept ⊢;omega)).trans
    exact ix i (by simp [gramVectorArgs,destination] at kept ⊢;omega)
  refine ⟨_,endState,execute_sequence _ _ _ _ _ _ _ first hf (execute_sequence _ _ _ _ _ _ _ ex hg last),
    halted_sequence _ _ _ (halted_sequence _ _ _ hy),?_,?_,?_,topE,?_,frame,keep,?_⟩
  · change 4+1+(u+1+2)≤gramColumnPrice n b;unfold gramColumnPrice;omega
  · apply resident.move (by rw [topE];have:=resident.live;omega) (fun x hx=>frame x (hx.trans_le resident.live))
    · intro i h
      exact (fin i (by simp [gramNatPorts,gramAdvance,destination] at h ⊢;omega)).trans
        ((indexed i h).trans (ix i (by simp [gramNatPorts,gramVectorArgs,destination] at h ⊢;omega)))
    · intro i h;exact (congrFun er i).trans ((real i h).trans (congrFun (run_reals gramVectorArgs s) i))
  · have kg:g.indices 178101=j:=(upper _ (by decide) (by decide)).trans ((ix _ (by decide)).trans rank)
    simp [endState,y,d,relocateState,run,gramAdvance,applyAssignment,destination,value,kg]
  · intro i hi
    rw [em]
    have wi:=errs i hi
    rw [ptrOut,top,gram_cached_product R c n i j words] at wi
    convert wi using 1 <;> congr 3 <;> omega
  · intro i hi;exact (congrFun er i).trans ((ureg i hi).trans (congrFun (run_reals gramVectorArgs s) i))
end NLARootBatch.MomentConstruction
end

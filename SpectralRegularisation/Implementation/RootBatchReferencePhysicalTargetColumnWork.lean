module

public import SpectralRegularisation.Implementation.RootBatchReferenceTargetColumnRoutesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode

theorem physical_target_column {n k r h T s:ℕ} (side:Bool) (x:Fin k→ℂ) (c:Fin r→ℂ)
    (z:ℂ) (tgt:Fin n) (I:GridKey) (col:ℕ) (a:MachineState) (pc:a.pc=0)
    (trm:a.indices 190379=s) (rank:a.indices (savedLowRank side)=r)
    (zero:a.indices 191408=0) (binary:a.indices 191409=0 ∨ a.indices 191409=1)
    (bit:a.indices 191409=1 ↔ I∈acceptedKeys x (if side then star z else z) T h)
    (pos:a.indices 190453=tgt.val) (column:a.indices 190451=col) (dim:a.indices 180000=n)
    (pole:NLAPolynomialDegree.readComplex a.memory (a.indices 113707) tgt.val=z)
    (entry:∀ cf:col<r,NLAPolynomialDegree.readComplex a.memory (a.indices (savedLowRank side+4)) (col*n+tgt.val)=c ⟨col,cf⟩)
    (center:cellCenterAt a=cellCenter (cellWidth h) I) (width:a.registers 190414=cellWidth h):
    let B:=a.indices 191411+2*(col*s)
    ∃ t f,execute (targetColumnStep side) t a=some f ∧ Halted (targetColumnStep side) f ∧ t≤14*s+65 ∧
      f.indices 190451=col+1 ∧ (∀ e,e<s → NLAPolynomialDegree.readComplex f.memory B e=paddedCoefficient x c (if side then star z else z) T h I col e) ∧
      (∀ y,y<B ∨ B+2*s≤y → f.memory y=a.memory y) ∧
      (∀ q,targetColumnIKept q → f.indices q=a.indices q) ∧ ∀ q,maskReKept q → f.registers q=a.registers q:=by
  intro B
  obtain ⟨prep,hp,_⟩:=program_correct routeTargetColumn a pc
  let e:MachineState:={run routeTargetColumn a with pc:=0}
  obtain ⟨addr,tr,ii⟩:=target_column_route a
  have base:e.indices 190405=B:=by simpa only [column,trm,B] using addr
  have ix(q:ℕ)(fit:q∉[191413,191412,190405,180012]):e.indices q=a.indices q:=ii _ fit
  have mem:e.memory=a.memory:=run_memory _ _
  have regs:e.registers=a.registers:=run_reals _ _
  have ib:e.indices 191409=a.indices 191409:=ix _ (by decide)
  obtain ⟨u,g,go,hg,cp,terms,other,gi,gr⟩:=padded_target_terms side x c z tgt col I e rfl (tr.trans trm)
    ((ix _ (by cases side <;> decide)).trans rank) ((ix _ (by decide)).trans zero) (ib.symm ▸ binary) (ib.symm ▸ bit)
    ((ix _ (by decide)).trans pos) ((ix _ (by decide)).trans column) ((ix _ (by decide)).trans dim)
    (by rw [ix 113707 (by decide),mem];exact pole)
    (by intro cf;rw [ix _ (by cases side <;> decide),mem];exact entry cf)
    (by change (⟨e.registers 190412,e.registers 190413⟩:ℂ)=_;rw [regs];exact center)
    ((congrFun regs _).trans width)
  rw [base] at terms other
  let g0:MachineState:={g with pc:=0}
  obtain ⟨last,hf,_⟩:=program_correct advanceTargetColumn g0 rfl
  obtain ⟨advance,fi⟩:=target_column_advance g0
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ prep hp (execute_sequence _ _ _ _ _ _ _ go hg last),
    halted_sequence _ _ _ (halted_sequence _ _ _ hf),?_,advance.trans (congrArg (·+1) ((gi 190451 (by decide)).trans ((ix _ (by decide)).trans column))),?_,?_,?_,?_⟩
  · change 5+1+(u+1+2)≤_;omega
  · intro exp lt;exact terms exp lt
  · intro z away;exact (congrFun (run_memory advanceTargetColumn g0) z).trans ((other z away).trans (congrFun mem z))
  · intro q k;have safe:=k.2;simp at safe
    exact (fi q (by tauto) (by tauto)).trans ((gi q k.1).trans (ix q (by simp;tauto)))
  · intro q k;exact (congrFun (run_reals advanceTargetColumn g0) q).trans ((gr q k).trans (congrFun regs q))
end NLARootBatch.MomentGeometry
end

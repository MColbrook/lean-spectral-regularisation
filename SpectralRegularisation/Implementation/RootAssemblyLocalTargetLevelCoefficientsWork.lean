module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetAdvanceCoefficientsWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetNearCoefficientWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentSpatialPricedScanWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLARootBatch.MomentConstruction NLARootBatch.Packed
def LevelCoefficients(side:Bool):=Scan.code 191401 193225 (nextTargetCoefficients side)
theorem level_coefficients {n r k T h s M G:ℕ}(side:Bool)(x:Fin k→ℂ)(cf:Fin r→ℂ)(z:ℂ)(tgt:Fin n)
    (key:ℕ→GridKey)(a:MachineState)(pc:a.pc=0)(start:a.indices 191401=0)(total:a.indices 193225=G)
    (radix:a.registers 190368=(2:ℝ)^h)(records:∀ j,j<G →
      StoredCandidate x (if side then star z else z) T h (key j) (a.indices 191400+4*j) a.memory)
    (terms:a.indices 190379=s)(maximum:a.indices 191410=M)(rank:a.indices (savedLowRank side)=r)
    (dim:a.indices 180000=n)(atT:a.indices 190453=tgt.val)
    (poleRoom:a.indices 113707+2*n≤a.indices 191420)(cfRoom:a.indices (savedLowRank side+4)+2*(r*n)≤a.indices 191420)
    (workspace:blockOffset (a.indices 191420) G M s≤a.indices 191400)
    (node:NLAPolynomialDegree.readComplex a.memory (a.indices 113707) tgt.val=z)
    (coef:∀ j:Fin r,NLAPolynomialDegree.readComplex a.memory (a.indices (savedLowRank side+4)) (j.val*n+tgt.val)=cf j):
    let B:=fun j=>blockOffset (a.indices 191420) j M s
    ∃ t f, execute (LevelCoefficients side) t a=some f ∧ Halted (LevelCoefficients side) f ∧
      t≤G*(M*(14*s+67)+55+11*Nat.clog 2 (k+1))+1 ∧ f.indices 191401=G ∧
      (∀ j,j<G → ∀ i,i<M → ∀ e,e<s → NLAPolynomialDegree.readComplex f.memory (B j+2*(i*s)) e=
          paddedCoefficient x cf (if side then star z else z) T h (key j) i e) ∧
      (∀ y,y<a.indices 191420 ∨ B G≤y → f.memory y=a.memory y) ∧
      (∀ q,coeffKept q → f.indices q=a.indices q) ∧ ∀ q,candidateBlockRKept q → f.registers q=a.registers q:=by
  intro B
  let vals:=fun (i j e:ℕ)=>paddedCoefficient x cf (if side then star z else z) T h (key i) j e
  let I:=fun (j:ℕ)(f:MachineState)=>
    (∀ i,i<j → ∀ col,col<M → ∀ e,e<s → NLAPolynomialDegree.readComplex f.memory (B i+2*(col*s)) e=vals i col e) ∧
    (∀ y,y<a.indices 191420 ∨ B j≤y → f.memory y=a.memory y) ∧
    (∀ q,coeffKept q → f.indices q=a.indices q) ∧ ∀ q,candidateBlockRKept q → f.registers q=a.registers q
  have nextB (j:ℕ):B (j+1)=B j+2*(M*s):=by dsimp [B,blockOffset];ring
  have mono {j l:ℕ}(le:j≤l):B j≤B l:=by
    dsimp [B,blockOffset];gcongr
  let bill:=M*(14*s+67)+53+11*Nat.clog 2 (k+1)
  have af(j:ℕ)(b:MachineState)(lt:j<G)(prev:I j b)(cur:b.indices 191401=j)(cap:b.indices 193225=G):
      ∃ u f,execute (nextTargetCoefficients side) u {b with pc:=0}=some f ∧ Halted (nextTargetCoefficients side) f ∧
        u≤bill ∧ I (j+1) f ∧ f.indices 191401=j+1 ∧ f.indices 193225=G:=by
    let c:MachineState:={b with pc:=0}
    obtain ⟨done,frame,idx,reg⟩:=prev
    have localOut:c.indices 191420=a.indices 191420:=idx _ (by decide)
    have nodes:c.indices 113707=a.indices 113707:=idx _ (by decide)
    have rankSlot:c.indices (savedLowRank side)=a.indices (savedLowRank side):=idx _ (by cases side <;>decide)
    have cw:c.indices (savedLowRank side+4)=a.indices (savedLowRank side+4):=idx _ (by cases side <;>decide)
    have raw:c.indices 191400=a.indices 191400:=idx _ (by decide)
    have keep(y:ℕ)(below:y<a.indices 191420):c.memory y=a.memory y:=frame y (Or.inl below)
    have candidateRecord:StoredCandidate x (if side then star z else z) T h (key j) (c.indices 191400+4*c.indices 191401) c.memory:=by
      rw [raw,show c.indices 191401=j from cur];apply (records j lt).copy
      intro y lo _;exact frame y (Or.inr (by have bnd: B j≤B G:=mono lt.le;change B G≤_ at workspace;omega))
    have zn:NLAPolynomialDegree.readComplex c.memory (c.indices 113707) tgt.val=z:=by
      rw [nodes,read_below _ _ _ (show a.indices 113707+2*tgt.val+2≤a.indices 191420 by have:=tgt.isLt;omega) keep,node]
    have vc (i:Fin r):NLAPolynomialDegree.readComplex c.memory (c.indices (savedLowRank side+4)) (i.val*n+tgt.val)=cf i:=by
      have endRow:=Nat.mul_le_mul_right n i.isLt;rw [Nat.succ_mul] at endRow
      have bound:a.indices (savedLowRank side+4)+2*(i.val*n+tgt.val)+2≤a.indices 191420:=by have:=tgt.isLt;omega
      rw [cw,read_below _ _ _ bound keep,coef i]
    obtain ⟨u,f,go,hf,cost,inc,words,unchange,fi,fr⟩:=next_target_coefficients side x cf z tgt (key j) c rfl
      ((reg _ (by decide)).trans radix) candidateRecord ((idx _ (by decide)).trans terms) ((idx _ (by decide)).trans maximum)
      (rankSlot.trans rank) ((idx _ (by decide)).trans dim) ((idx _ (by decide)).trans atT)
      (by rw [nodes,localOut];exact poleRoom) (by rw [cw,localOut];exact cfRoom) zn vc
    have atB:blockOffset (c.indices 191420) (c.indices 191401) M s=B j:=by rw [localOut,show c.indices 191401=j from cur]
    rw [atB] at words unchange
    refine ⟨u,f,go,hf,cost,⟨?_,?_,fun q use=>(fi q use).trans (idx q use),fun q use=>(fr q use).trans (reg q use)⟩,
      inc.trans (congrArg (·+1) cur),(fi _ (by decide)).trans cap⟩
    · intro i hi col hc e he;by_cases same:i=j
      · subst i;exact words col hc e he
      · have earlier:i<j:=by omega
        have ci:=Nat.mul_le_mul_right s hc;rw [Nat.succ_mul] at ci
        have hiB:B (i+1)≤B j:=mono (by omega)
        rw [nextB] at hiB
        have room:B i+2*(col*s)+2*e+2≤B j:=by omega
        exact (read_below _ _ _ room (fun y hy=>unchange y (Or.inl hy))).trans (done i earlier col hc e he)
    · intro y out
      have low:a.indices 191420≤B j:=by dsimp [B,blockOffset];omega
      rw [nextB] at out
      exact (unchange y (by omega)).trans (frame y (by omega))
  have initial:I 0 a:=⟨fun _ h=>by omega,fun _ _=>rfl,fun _ _=>rfl,fun _ _=>rfl⟩
  obtain ⟨t,f,go,hf,cost,result,last,_⟩:=scan_by_local_price 191401 193225 G (nextTargetCoefficients side) I (fun _=>bill) af a initial start total
  have reset:{a with pc:=0}=a:=by rw [←pc]
  rw [reset] at go
  refine ⟨_,_,go,hf,?_,last,result.1,result.2.1,result.2.2.1,result.2.2.2⟩
  have normalized : bill+2=M*(14*s+67)+55+11*Nat.clog 2 (k+1):=by dsimp [bill];omega
  simpa [normalized] using cost
end NLARootBatch.LocalTarget
end

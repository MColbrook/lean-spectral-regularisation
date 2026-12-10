module

public import SpectralRegularisation.Implementation.RootAssemblyMomentSpatialResidentPublishWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentPlanarIntegerDigitsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 1700000
namespace NLARootBatch.MomentConstruction
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootBatch.Packed NLARootBatch.TriangularPreparation
open scoped Matrix.Norms.L2Operator

def planarGramComponent (a:MachineState)(n p rows cols:ℕ)(part:Bool)(i j:ℕ):ℝ:=
  (storedGramDigit a rows cols part i j:ℝ)*groupMesh (momentPackingBits n p)

theorem pack_planar_gram (a:MachineState)(pc:a.pc=0){n d p rows cols:ℕ}{R:ℕ→ℕ→ℂ}{row:Fin rows→Fin (n-d)}{col:Fin cols→Fin (n-d)}
    (cert:PlanarIntegerGram n d p rows cols R row col a)(n2:2≤n)(size:cols≤n)
    (bits:a.indices 187463=momentPackingBits n p)(shift:a.registers 187465=(groupMantissa (momentPackingBits n p):ℝ))
    (radix:a.registers 187466=((2^(26*momentPackingBits n p):ℕ):ℝ)):
    let b:=momentPackingBits n p
    let M:=planarGramComponent a n p rows cols
    ∃ t f,execute buildSpatialResident t a=some f ∧ Halted buildSpatialResident f ∧
      t≤11*rows+2*(cols*(15*rows+12))+9*b+147 ∧ ResidentR f n b rows cols M ∧
      (∀part,a.indices 31≤f.indices (nextColumn part) ∧ a.indices 31≤f.indices (nextBias part)) ∧
      f.indices 31=a.indices 31+2*(rows+cols) ∧ (∀x,x<a.indices 31 → f.memory x=a.memory x) ∧
      (∀ i,186000≤ i → f.indices i=a.indices i ∧ f.registers i=a.registers i) ∧
      (∀ (i:Fin rows)(j:Fin cols),‖32*(⟨M false i j,M true i j⟩:ℂ)-
        ((tailMatrix d n R)ᴴ*tailMatrix d n R) (row i) (col j)‖≤2*((2:ℝ)^p)⁻¹):=by
  intro b M
  let Z:=storedGramDigit a rows cols
  obtain ⟨inputs,acc⟩:=cert.digits
  obtain ⟨u,c,first,hc,time,top,_,packed,old,high,fresh,rowsWord,colsWord⟩:=
    prepare_fresh_integer_planes a pc (26*b) rows cols (groupMantissa b:ℤ) Z cert.dimensions.1 cert.dimensions.2
      shift radix cert.span (fun part i hi j hj=>(inputs part i hi j hj).1)
  let c0:MachineState:={c with pc:=0}
  obtain ⟨f,ex,hf,encoded,height,width,mesh,sh,rd,place,ptrs,front,mem,hi⟩:=publish_spatial_scalar_ports c0 rfl b rows cols
    ((high 187463 (by decide)).1.trans bits) rowsWord colsWord
  let out:=relocateState integerPlanesProgram.length f
  have budget:(2*n)^4≤2^b:=moment_packing_budget n p
  have final:out.indices 31=a.indices 31+2*(rows+cols):=front.trans top
  have fr:out.memory=c.memory:=mem
  refine ⟨_,out,execute_sequence _ _ _ _ _ _ _ first hc ex,halted_sequence _ _ _ hf,?_,
    ⟨width,height,encoded,mesh,sh,rd,place,n2,size,budget,?_,?_,?_,?_⟩,?_,final,?_,?_,?_⟩
  · change u+1+(9*b+3*rows+57)≤_;omega
  · intro part i ri j cj;exact (inputs part i ri j cj).2.1
  · intro part;change f.indices (nextColumn part)+cols≤f.indices 31;rw [(ptrs part).1,front];exact (packed part).1
  · intro part;change f.indices (nextBias part)+rows≤f.indices 31;rw [(ptrs part).2,front];exact (packed part).2.1
  · intro part;change Resident _ _ _ _ _ (f.indices (nextColumn part)) (f.indices (nextBias part)) f.memory
    rw [(ptrs part).1,(ptrs part).2,mem]
    have point:∀i j,meshInt (M part i j) (groupMesh b)=Z part i j:=by
      intro i j;exact mesh_integer_identity (Z part i j) b
    simpa only [point] using (packed part).2.2
  · intro part;exact ⟨(ptrs part).1 ▸ (fresh part).1,(ptrs part).2 ▸ (fresh part).2⟩
  · intro x hx;exact (congrFun fr x).trans (old x hx)
  · intro i lo;exact ⟨(hi i lo).1.trans (high i lo).1,(hi i lo).2.trans (high i lo).2⟩
  · intro i j
    have e:(⟨M false i j,M true i j⟩:ℂ)=(groupMesh b:ℂ)*(⟨(Z false i j:ℝ),(Z true i j:ℝ)⟩:ℂ):=by
      apply Complex.ext <;>simp [M,Z,b,planarGramComponent,Complex.mul_re,Complex.mul_im,mul_comm]
    rw [e,←mul_assoc];exact acc i j
end NLARootBatch.MomentConstruction
end

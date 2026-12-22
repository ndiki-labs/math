module
import all C13LateTerminalPath
import all C13Order47AttachmentSums
import all C13PentagonPairTerminalCut

/-! Christian Hissibini, private. Cover a prescribed 24-vertex terminal
path by disjoint triples or pairs and charge the actual pentagon contacts. -/
namespace Erdos556External.C13LatePathWindows

open RamseyC12 C12RostaFrame Erdos556.OddWindows C13ShortestOddRim
open C12ShortCircumference (relation)
open C13RimCutContacts (count)
open C13Order47AttachmentSums (charge cap)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

private theorem triple (a b c : Nat) (aa : a≤2) (bb : b≤2) (cc : c≤2)
    (left : a=2 → b=2 → False) (right : b=2 → c=2 → False) (far : a=2 → c=2 → False) :
    a+b+c≤4 := by
  by_cases a2 : a=2
  · have b2 : b≠2 := left a2
    have c2 : c≠2 := far a2
    omega
  by_cases b2 : b=2
  · have c2 : c≠2 := right b2
    omega
  omega

private def placement (ij : Fin 8 × Fin 3) : Fin 24 :=
  ⟨12*(ij.1.val/4)+ij.1.val%4+4*ij.2.val,by have a:=ij.1.isLt;have b:=ij.2.isLt;omega⟩

private theorem placement_bijection : Function.Bijective placement := by
  have inj : ∀ i j : Fin 8 × Fin 3,(placement i).val=(placement j).val → i=j := by decide +kernel
  have sur : ∀ i : Fin 24,∃ j : Fin 8 × Fin 3,(placement j).val=i.val := by decide +kernel
  exact ⟨fun i j h=>inj i j (congrArg Fin.val h),fun i=>let ⟨j,h⟩:=sur i;⟨j,Fin.ext h⟩⟩

private theorem sum_three (f : Fin 3→Nat) : (∑ i,f i)=f 0+f 1+f 2 := by
  have eq : (Finset.univ : Finset (Fin 3))={0,1,2} := by decide +kernel
  rw [eq,Finset.sum_insert (by decide : (0 : Fin 3)∉({1,2}:Finset (Fin 3))),
    Finset.sum_insert (by decide : (1 : Fin 3)∉({2}:Finset (Fin 3))),Finset.sum_singleton]
  omega

theorem strong {n m : Nat} (G : Graph n) (P Q : Rim G 5) (L : Fin m ↪ Fin n)
    (apart : Disjoint (Set.range P.vertices) (Set.range Q.vertices))
    (pc : Disjoint (Set.range P.vertices) (Set.range L)) (qc : Disjoint (Set.range Q.vertices) (Set.range L))
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13) (strong : 2≤count P Q)
    (walk : Path (relation (G.induced L L.injective)).Adj 24) :
    (∑ x,(charge P L x+charge Q L x))≤4*m-32 := by
  classical
  let H := G.induced L L.injective
  let f := charge P L
  let g := charge Q L
  let E : Fin 24 ↪ Fin m := ⟨walk.vertex,walk.injective⟩
  let S := Finset.univ.map E
  have Ssize : S.card=24 := by simp [S]
  have distinct : 24≤m := by simpa using Fintype.card_le_of_injective E E.injective
  have reverse : 2≤count Q P := by rwa [C13RimCutContacts.symmetric]
  have small (u : Fin 8) : (∑ v : Fin 3,(f (E (placement (u,v)))+g (E (placement (u,v)))))≤8 := by
    let a := 12*(u.val/4)+u.val%4
    have room : a+8<24 := by
      have p := u.isLt
      dsimp [a]
      omega
    let x := E ⟨a,by omega⟩
    let y := E ⟨a+4,by omega⟩
    let z := E ⟨a+8,room⟩
    obtain ⟨xy⟩ := C13LateTerminalPath.interval (G:=H) walk a 4 (by omega)
    obtain ⟨yz⟩ := C13LateTerminalPath.interval (G:=H) walk (a+4) 4 (by omega)
    obtain ⟨xz⟩ := C13LateTerminalPath.interval (G:=H) walk a 8 room
    change (relation H).SimplePath 4 x y at xy
    change (relation H).SimplePath 4 y z at yz
    change (relation H).SimplePath 8 x z at xz
    have left := triple (f x) (g y) (f z) (cap G P L short pc x) (cap G Q L short qc y) (cap G P L short pc z)
      (fun p q => by
        have cut := C13PentagonPairTerminalCut.at_most_one G P Q L short avoid apart pc qc xy (Or.inl rfl) p q
        omega)
      (fun q p => by
        have cut := C13PentagonPairTerminalCut.at_most_one G Q P L short avoid apart.symm qc pc yz (Or.inl rfl) q p
        omega)
      (fun p q=>avoid (C13PentagonEightContacts.closes G P L short pc p q xz))
    have right := triple (g x) (f y) (g z) (cap G Q L short qc x) (cap G P L short pc y) (cap G Q L short qc z)
      (fun q p => by
        have cut := C13PentagonPairTerminalCut.at_most_one G Q P L short avoid apart.symm qc pc xy (Or.inl rfl) q p
        omega)
      (fun p q => by
        have cut := C13PentagonPairTerminalCut.at_most_one G P Q L short avoid apart pc qc yz (Or.inl rfl) p q
        omega)
      (fun p q=>avoid (C13PentagonEightContacts.closes G Q L short qc p q xz))
    rw [sum_three]
    change f x+g x+(f y+g y)+(f z+g z)≤8
    omega
  let equiv := Equiv.ofBijective placement placement_bijection
  have packed : (∑ x∈S,(f x+g x))≤64 := by
    unfold S
    rw [Finset.sum_map]
    have reindex := Fintype.sum_equiv equiv (fun ij=>f (E (placement ij))+g (E (placement ij)))
      (fun i=>f (E i)+g (E i)) (fun _=>rfl)
    rw [←reindex,Fintype.sum_prod_type]
    have sum := Finset.sum_le_sum (s:=Finset.univ) (fun u _=>small u)
    simpa only [Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] using sum
  have pad := C13Order47AttachmentSums.complement Finset.univ S (Finset.subset_univ _)
    (fun x=>f x+g x) (fun x _=>
      Nat.add_le_add (cap G P L short pc x) (cap G Q L short qc x))
  rw [Ssize,Finset.card_univ,Fintype.card_fin] at pad
  change (∑ x,(f x+g x))≤4*m-32
  omega

private def placements (ij : Fin 8 × Fin 2) : Fin 24 :=
  ⟨ij.1.val+8*ij.2.val,by have a:=ij.1.isLt;have b:=ij.2.isLt;omega⟩

private theorem placements_injective : Function.Injective placements := by
  have inj : ∀ i j : Fin 8 × Fin 2,(placements i).val=(placements j).val → i=j := by decide +kernel
  exact fun i j h=>inj i j (congrArg Fin.val h)

private theorem sum_two (f : Fin 2→Nat) : (∑ i,f i)=f 0+f 1 := by
  have eq : (Finset.univ : Finset (Fin 2))={0,1} := by decide +kernel
  rw [eq,Finset.sum_insert (by decide : (0 : Fin 2)∉({1}:Finset (Fin 2))),Finset.sum_singleton]

theorem two_contacts {n m : Nat} (G : Graph n) (P Q : Rim G 5) (L : Fin m ↪ Fin n)
    (pc : Disjoint (Set.range P.vertices) (Set.range L)) (qc : Disjoint (Set.range Q.vertices) (Set.range L))
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (walk : Path (relation (G.induced L L.injective)).Adj 24) :
    (∑ x,(charge P L x+charge Q L x))≤4*m-16 := by
  classical
  let H := G.induced L L.injective
  let f := charge P L
  let g := charge Q L
  let E : Fin 24 ↪ Fin m := ⟨walk.vertex,walk.injective⟩
  let F : Fin 8 × Fin 2 ↪ Fin m := ⟨E ∘ placements,E.injective.comp placements_injective⟩
  let S := Finset.univ.map F
  have Ssize : S.card=16 := by simp [S]
  have distinct : 24≤m := by simpa using Fintype.card_le_of_injective E E.injective
  have pair (u : Fin 8) : (∑ v : Fin 2,(f (F (u,v))+g (F (u,v))))≤6 := by
    let x := F (u,0)
    let y := F (u,1)
    obtain ⟨path⟩ := C13LateTerminalPath.interval (G:=H) walk u.val 8 (by have h:=u.isLt;omega)
    change (relation H).SimplePath 8 x y at path
    have left (R : Rim G 5) (fresh : Disjoint (Set.range R.vertices) (Set.range L)) :
        charge R L x+charge R L y≤3 := by
      have a := cap G R L short fresh x
      have b := cap G R L short fresh y
      by_contra! big
      have twoX : charge R L x=2 := by omega
      have twoY : charge R L y=2 := by omega
      exact avoid (C13PentagonEightContacts.closes G R L short fresh twoX twoY path)
    have a : f x+f y≤3 := left P pc
    have b : g x+g y≤3 := left Q qc
    rw [sum_two]
    change f x+g x+(f y+g y)≤6
    omega
  have packed : (∑ x∈S,(f x+g x))≤48 := by
    unfold S
    rw [Finset.sum_map,Fintype.sum_prod_type]
    have sum := Finset.sum_le_sum (s:=Finset.univ) (fun u _=>pair u)
    simpa only [Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] using sum
  have pad := C13Order47AttachmentSums.complement Finset.univ S (Finset.subset_univ _)
    (fun x=>f x+g x) (fun x _=>
      Nat.add_le_add (cap G P L short pc x) (cap G Q L short qc x))
  rw [Ssize,Finset.card_univ,Fintype.card_fin] at pad
  change (∑ x,(f x+g x))≤4*m-16
  omega

#print axioms strong
#print axioms two_contacts
end Erdos556External.C13LatePathWindows


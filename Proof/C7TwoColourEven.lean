module
import all C7TwoColourOutside

/-! For an even monochromatic rim in K13, the opposite colour either
shortens the rim by one or occupies two cliques with a star between
them. The latter configuration yields a monochromatic C7. -/
namespace Erdos556External.C7TwoColourEven

open C7BondyErdosShortening C7TwoColourShoreRoutes
open C13CliqueTenRowLedger (row)
open RamseyC9 (cycleStep)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private abbrev side (m : Fin 3) := m.val+4

private def shoreIndex (m : Fin 3) (b : Bool) : Fin (side m) ↪ Fin (evenOrder m) :=
  ⟨fun i=>⟨2*i.val+b.toNat,by have hi:=i.isLt;cases b <;> simp [side] at hi ⊢ <;> omega⟩,
    fun i j e=>Fin.ext (by have same := congrArg Fin.val e; change 2*i.val+b.toNat=2*j.val+b.toNat at same;omega)⟩

private def shore (m : Fin 3) (f : Fin (evenOrder m) ↪ Fin 13) (b : Bool) : Finset (Fin 13) :=
  Finset.univ.map ((shoreIndex m b).trans f)

private theorem card_shore (m : Fin 3) (f : Fin (evenOrder m) ↪ Fin 13) (b : Bool) :
    (shore m f b).card=side m := by simp [shore]

private theorem in_shore (m : Fin 3) (f : Fin (evenOrder m) ↪ Fin 13) (b : Bool) (i : Fin (evenOrder m)) :
    f i∈shore m f b ↔ i.val%2=b.toNat := by
  have val (j : Fin (side m)) : (shoreIndex m b j).val=2*j.val+b.toNat := rfl
  constructor
  · intro here
    obtain ⟨j,_,eq⟩ := Finset.mem_map.mp here
    have e := f.injective eq
    have h := congrArg Fin.val e
    rw [val] at h
    cases b <;> simp at h ⊢ <;> omega
  intro h
  let j : Fin (side m) := ⟨i.val/2,by have := i.isLt;change i.val<2*m.val+7+1 at this;change i.val/2<m.val+4;omega⟩
  have e : shoreIndex m b j=i := Fin.ext (by rw [val];dsimp [j];omega)
  exact Finset.mem_map.mpr ⟨j,Finset.mem_univ _,congrArg f e⟩

private theorem apart (m : Fin 3) (f : Fin (evenOrder m) ↪ Fin 13) :
    Disjoint (shore m f false) (shore m f true) := by
  refine Finset.disjoint_left.mpr ?_
  intro u iu ju
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp iu
  have aa : f (shoreIndex m false i)∈shore m f false := Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have e0 := (in_shore m f false _).mp aa
  have e1 := (in_shore m f true _).mp ju
  change _=0 at e0
  change _=1 at e1
  omega

private theorem neighbors (m : Fin 3) :
    ∀ i : Fin (evenOrder m),
       cycleStep i 1≠cycleStep i (evenOrder m-1) ∧
       cycleStep (cycleStep i (evenOrder m-1)) 1=i ∧
       (cycleStep i 1).val%2=1-i.val%2 ∧
       (cycleStep i (evenOrder m-1)).val%2=1-i.val%2 ∧
       cycleStep i 1≠i ∧ cycleStep i (evenOrder m-1)≠i := by
  fin_cases m <;> decide +kernel

private theorem degree (m : Fin 3) (f : Fin (evenOrder m) ↪ Fin 13)
    {c : Fin 13→Fin 13→Bool} (symm : Symmetric c) (shade : Bool)
    (rim : ∀ i,c (f i) (f (cycleStep i 1))=shade) (b : Bool) {hub : Fin 13}
    (inSide : hub∈shore m f b) : 2≤(row (graph c symm shade) (shore m f (!b)) hub).card := by
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp inSide
  let i := shoreIndex m b j
  have here : f i ∈ shore m f b := Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩
  have hi := (in_shore m f b i).mp here
  let y := cycleStep i 1
  let z := cycleStep i (evenOrder m-1)
  have ⟨apart,prev,py,pz,dy,dz⟩ := neighbors m i
  change y≠z at apart
  change cycleStep z 1=i at prev
  change y.val%2=1-i.val%2 at py
  change z.val%2=1-i.val%2 at pz
  have py' : y.val%2=(!b).toNat := by cases b <;> simp_all
  have pz' : z.val%2=(!b).toNat := by cases b <;> simp_all
  have eq : f y≠f z := fun h=>apart (f.injective h)
  have yz : ({f y,f z} : Finset (Fin 13)) ⊆ row (graph c symm shade) (shore m f (!b)) (f i) := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact Finset.mem_filter.mpr ⟨(in_shore m f _ _).mpr py',adjacent.mpr
        ⟨fun h=>dy (f.injective h).symm,rim i⟩⟩
    · refine Finset.mem_filter.mpr ⟨(in_shore m f _ _).mpr pz',adjacent.mpr
        ⟨fun h=>dz (f.injective h).symm,?_⟩⟩
      have edge := rim z
      rw [prev] at edge
      exact (symm _ _).trans edge
  change 2≤(row (graph c symm shade) (shore m f (!b)) (f i)).card
  simpa only [Finset.card_pair eq] using Finset.card_le_card yz

private theorem clique (m : Fin 3) (f : Fin (evenOrder m) ↪ Fin 13)
    {c : Fin 13→Fin 13→Bool} (symm : Symmetric c) (shade : Bool)
    (rim : ∀ i,c (f i) (f (cycleStep i 1))=shade)
    (avoid : ∀ z,¬Mono c (evenOrder m-1) z) (b : Bool) :
    IsClique c (!shade) (shore m f b) := by
  have forbid (s : Bool) : ¬Mono (fun i j=>c (f i) (f j)) (evenOrder m-1) s := by
    rintro ⟨g,inj,edges⟩
    exact avoid s ⟨f∘g,f.injective.comp inj,edges⟩
  intro x hx y hy ne
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hy
  have ix := (in_shore m f b (shoreIndex m b i)).mp (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  have iy := (in_shore m f b (shoreIndex m b j)).mp (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  exact even_classes m (fun i j=>c (f i) (f j)) shade (fun i j=>symm (f i) (f j)) rim forbid
    _ _ (fun same=>ne (congrArg f same)) (ix.trans iy.symm)

private theorem only_star {c : Fin 13→Fin 13→Bool} (shade : Bool) {A B : Finset (Fin 13)}
    (someA : A.Nonempty) (fork : ∀ x∈A,∀ x'∈A,∀ y∈B,∀ y'∈B,
      x≠x' → y≠y' → c x y=(!shade) → c x' y'=(!shade) → False) :
    (∃ hub∈A,∀ x∈A,∀ y∈B,x≠hub→c x y=shade) ∨
    (∃ hub∈B,∀ x∈A,∀ y∈B,y≠hub→c x y=shade) := by
  classical
  have opposite {q : Bool} (h : q≠shade) : q=(!shade) := by
    cases q <;> cases shade <;> simp_all
  by_cases marked : ∃ x∈A,∃ y∈B,c x y=(!shade)
  · obtain ⟨x,hx,y,hy,xy⟩ := marked
    by_cases more : ∃ u∈A,∃ v∈B,u≠x ∧ c u v=(!shade)
    · obtain ⟨u,hu,v,hv,ux,uv⟩ := more
      have same : y=v := Classical.byContradiction fun ne=>fork x hx u hu y hy v hv ux.symm ne xy uv
      right
      refine ⟨y,hy,?_⟩
      intro a ha b hb by'
      apply Classical.byContradiction
      intro wrong
      by_cases ax : a=x
      · exact fork a ha u hu b hb v hv (by simpa [ax] using ux.symm) (by simpa [←same] using by') (opposite wrong) uv
      exact fork a ha x hx b hb y hy ax by' (opposite wrong) xy
    left
    exact ⟨x,hx,fun a ha b hb ax=>Classical.byContradiction fun h=>more ⟨a,ha,b,hb,ax,opposite h⟩⟩
  obtain ⟨x,hx⟩ := someA
  left
  exact ⟨x,hx,fun a ha b hb _=>Classical.byContradiction fun h=>marked ⟨a,ha,b,hb,opposite h⟩⟩

theorem shorten_or_finish {c : Fin 13→Fin 13→Bool} (symm : Symmetric c)
    (m : Fin 3) (shade : Bool) (mono : Mono c (evenOrder m) shade) :
    (∃ j,Mono c (evenOrder m-1) j) ∨ ∃ j,Mono c 7 j := by
  classical
  by_cases witness : ∃ j,Mono c (evenOrder m-1) j
  · exact .inl witness
  obtain ⟨v,inj,rim⟩ := mono
  let f : Fin (evenOrder m) ↪ Fin 13 := ⟨v,inj⟩
  let A := shore m f false
  let B := shore m f true
  have ab : Disjoint A B := apart m f
  have aSize : A.card=side m := card_shore m f false
  have bSize : B.card=side m := card_shore m f true
  have room : 4≤side m := Nat.le_add_left 4 m.val
  have aClique := clique m f symm shade rim (fun j h=>witness ⟨j,h⟩) false
  have bClique := clique m f symm shade rim (fun j h=>witness ⟨j,h⟩) true
  have count : 2*side m-1=evenOrder m-1 := by
    change 2*(m.val+4)-1=2*m.val+7+1-1
    omega
  have fork (x : Fin 13) (hx : x∈A) (x' : Fin 13) (hx' : x'∈A)
      (y : Fin 13) (hy : y∈B) (y' : Fin 13) (hy' : y'∈B)
      (xx : x≠x') (yy : y≠y') (xy : c x y=(!shade)) (x'y' : c x' y'=(!shade)) : False := by
    apply witness
    refine ⟨!shade,?_⟩
    rw [←count]
    exact from_two_crossings symm ab aClique bClique room aSize.ge bSize.ge hx hx' hy hy' xx yy xy x'y'
  right
  by_contra! absent
  have choose (w : Fin 13) (out : w∉A∪B) : (∀ x∈A,c w x≠shade) ∨ (∀ y∈B,c w y≠shade) := by
    by_contra! bad
    obtain ⟨⟨a,ha,wa⟩,b,hb,wb⟩ := bad
    apply absent shade
    rcases only_star shade (Finset.card_pos.mp (by omega) : A.Nonempty) fork with ⟨hub,hh,star⟩|⟨hub,hh,star⟩
    · exact from_star symm ab (by omega) (by omega) star (degree m f symm shade rim false hh)
        ha hb out wa wb
    exact from_star symm ab.symm (by omega) (by omega) (fun y hy x hx ne=>(symm y x).trans (star x hx y hy ne))
      (degree m f symm shade rim true hh) hb ha (by simpa [Finset.union_comm] using out) wb wa
  exact absent (!shade) (C7TwoColourOutside.from_outside symm shade ab aSize bSize room aClique bClique choose)

#print axioms shorten_or_finish
end Erdos556External.C7TwoColourEven

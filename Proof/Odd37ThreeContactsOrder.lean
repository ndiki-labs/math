module
import all Erdos556External.ExactLongDetours

namespace Erdos556External.Odd37ThreeContactsOrder
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

private def base (right : Bool) : Nat := if right then 3 else 0
private def firstCenter (right rotated : Bool) : Fin 7 :=
  ⟨base right+(if rotated then 2 else 1),by cases right <;> cases rotated <;> decide⟩
private def secondCenter (right rotated : Bool) : Fin 7 :=
  ⟨base right+(if rotated then 1 else 2),by cases right <;> cases rotated <;> decide⟩
private def leftAttach (right : Bool) (pair : Fin 3) : Fin 7 :=
  ⟨base right+(if pair=2 then 1 else 0),by
    have bound : base right≤3 := by cases right <;> decide
    by_cases e : pair=2 <;> simp [e] <;> omega⟩
private def rightAttach (right : Bool) (pair : Fin 3) : Fin 7 :=
  ⟨base right+(if pair=0 then 2 else 3),by
    have bound : base right≤3 := by cases right <;> decide
    by_cases e : pair=0 <;> simp [e] <;> omega⟩

def allowed (full less missed i j k : Fin 7) : Option (Fin 7)→Option (Fin 7)→Prop
  | none,none => False
  | some x,none | none,some x => x=i ∨ x=j ∨ x=k
  | some x,some y =>
      x.val+1=y.val ∨ y.val+1=x.val ∨ (x=full ∧ y≠full) ∨ (y=full ∧ x≠full) ∨
        (x=less ∧ y≠less ∧ y≠missed) ∨ (y=less ∧ x≠less ∧ x≠missed)

private instance (f l m i j k : Fin 7) (x y : Option (Fin 7)) :
    Decidable (allowed f l m i j k x y) := by
  cases x <;> cases y <;> unfold allowed <;> infer_instance

def Third (i j k : Fin 7) : Prop :=
  k≠i ∧ k.val+1≠i.val ∧ i.val+1≠k.val ∧
  k≠j ∧ k.val+1≠j.val ∧ j.val+1≠k.val

private instance (i j k : Fin 7) : Decidable (Third i j k) := by unfold Third;infer_instance

private def code (right rotated : Bool) (pair : Fin 3) (missed k : Fin 7) : Nat :=
  ((((if right then 1 else 0)*2+(if rotated then 1 else 0))*3+pair.val)*7+missed.val)*7+k.val

private def orders : Nat→List (Option (Fin 7))
  | 4 => [some 0, some 1, some 3, some 2, none, some 4, some 5, some 6]
  | 5 => [some 0, some 1, some 3, some 4, some 2, none, some 5, some 6]
  | 6 => [some 0, some 1, some 3, some 4, some 5, some 2, none, some 6]
  | 11 => [some 0, some 1, some 3, some 2, none, some 4, some 5, some 6]
  | 12 => [some 0, some 1, some 3, some 4, some 2, none, some 5, some 6]
  | 13 => [some 0, some 1, some 3, some 4, some 5, some 2, none, some 6]
  | 18 => [some 0, some 1, some 3, some 2, none, some 4, some 5, some 6]
  | 19 => [some 0, some 1, some 3, some 4, some 2, none, some 5, some 6]
  | 20 => [some 0, some 1, some 3, some 4, some 5, some 2, none, some 6]
  | 25 => [some 0, some 1, some 3, some 2, none, some 4, some 5, some 6]
  | 26 => [some 0, some 1, some 3, some 4, some 2, none, some 5, some 6]
  | 27 => [some 0, some 1, some 3, some 4, some 5, some 2, none, some 6]
  | 32 => [some 0, some 1, some 3, some 2, none, some 4, some 5, some 6]
  | 33 => [some 0, some 1, some 3, some 4, some 5, none, some 2, some 6]
  | 34 => [some 0, some 1, some 3, some 4, some 5, some 2, none, some 6]
  | 39 => [some 0, some 1, some 3, some 2, none, some 4, some 5, some 6]
  | 40 => [some 0, some 1, some 3, some 4, some 2, none, some 5, some 6]
  | 41 => [some 0, some 1, some 5, some 4, some 3, some 2, none, some 6]
  | 46 => [some 0, some 1, some 3, some 2, none, some 4, some 5, some 6]
  | 47 => [some 0, some 1, some 3, some 4, some 2, none, some 5, some 6]
  | 48 => [some 0, some 1, some 3, some 4, some 5, some 2, none, some 6]
  | 54 => [some 0, some 1, some 2, some 4, some 3, none, some 5, some 6]
  | 55 => [some 0, some 1, some 2, some 5, some 4, some 3, none, some 6]
  | 61 => [some 0, some 1, some 2, some 4, some 3, none, some 5, some 6]
  | 62 => [some 0, some 1, some 2, some 5, some 4, some 3, none, some 6]
  | 68 => [some 0, some 1, some 2, some 4, some 3, none, some 5, some 6]
  | 69 => [some 0, some 1, some 2, some 5, some 4, some 3, none, some 6]
  | 75 => [some 0, some 1, some 2, some 4, some 3, none, some 5, some 6]
  | 76 => [some 0, some 1, some 2, some 5, some 4, some 3, none, some 6]
  | 82 => [some 0, some 1, some 4, some 3, none, some 5, some 2, some 6]
  | 83 => [some 0, some 1, some 2, some 5, some 4, some 3, none, some 6]
  | 89 => [some 0, some 1, some 2, some 4, some 3, none, some 5, some 6]
  | 90 => [some 0, some 1, some 5, some 4, some 2, some 3, none, some 6]
  | 96 => [some 0, some 1, some 2, some 4, some 3, none, some 5, some 6]
  | 97 => [some 0, some 1, some 2, some 5, some 4, some 3, none, some 6]
  | 103 => [some 0, some 1, some 2, some 4, some 3, none, some 5, some 6]
  | 104 => [some 0, some 1, some 2, some 5, some 4, some 3, none, some 6]
  | 110 => [some 0, some 1, some 2, some 4, some 3, none, some 5, some 6]
  | 111 => [some 0, some 1, some 2, some 5, some 4, some 3, none, some 6]
  | 117 => [some 0, some 1, some 2, some 4, some 3, none, some 5, some 6]
  | 118 => [some 0, some 1, some 2, some 5, some 4, some 3, none, some 6]
  | 124 => [some 0, some 1, some 2, some 4, some 3, none, some 5, some 6]
  | 125 => [some 0, some 1, some 2, some 5, some 4, some 3, none, some 6]
  | 131 => [some 0, some 1, some 4, some 3, none, some 5, some 2, some 6]
  | 132 => [some 0, some 1, some 2, some 5, some 4, some 3, none, some 6]
  | 138 => [some 0, some 1, some 2, some 4, some 3, none, some 5, some 6]
  | 139 => [some 0, some 1, some 5, some 4, some 2, some 3, none, some 6]
  | 145 => [some 0, some 1, some 2, some 4, some 3, none, some 5, some 6]
  | 146 => [some 0, some 1, some 2, some 5, some 4, some 3, none, some 6]
  | 151 => [some 0, some 1, some 3, some 2, none, some 4, some 5, some 6]
  | 152 => [some 0, some 1, some 3, some 4, some 2, none, some 5, some 6]
  | 153 => [some 0, some 1, some 3, some 4, some 5, some 2, none, some 6]
  | 158 => [some 0, some 1, some 3, some 2, none, some 4, some 5, some 6]
  | 159 => [some 0, some 1, some 3, some 4, some 2, none, some 5, some 6]
  | 160 => [some 0, some 1, some 3, some 4, some 5, some 2, none, some 6]
  | 165 => [some 0, some 1, some 3, some 2, none, some 4, some 5, some 6]
  | 166 => [some 0, some 1, some 3, some 4, some 2, none, some 5, some 6]
  | 167 => [some 0, some 1, some 3, some 4, some 5, some 2, none, some 6]
  | 172 => [some 0, none, some 2, some 3, some 4, some 1, some 5, some 6]
  | 173 => [some 0, some 1, some 4, some 3, some 2, none, some 5, some 6]
  | 174 => [some 0, some 1, some 5, some 4, some 3, some 2, none, some 6]
  | 179 => [some 0, some 1, some 3, some 2, none, some 4, some 5, some 6]
  | 180 => [some 0, some 1, some 3, some 4, some 2, none, some 5, some 6]
  | 181 => [some 0, some 1, some 3, some 4, some 5, some 2, none, some 6]
  | 186 => [some 0, some 1, some 3, some 2, none, some 4, some 5, some 6]
  | 187 => [some 0, some 1, some 3, some 4, some 2, none, some 5, some 6]
  | 188 => [some 0, some 1, some 3, some 4, some 5, some 2, none, some 6]
  | 193 => [some 0, some 1, some 3, some 2, none, some 4, some 5, some 6]
  | 194 => [some 0, some 1, some 3, some 4, some 2, none, some 5, some 6]
  | 195 => [some 0, some 1, some 3, some 4, some 5, some 2, none, some 6]
  | 201 => [some 0, some 1, some 2, some 4, some 3, none, some 5, some 6]
  | 202 => [some 0, some 1, some 2, some 5, some 4, some 3, none, some 6]
  | 208 => [some 0, some 1, some 2, some 4, some 3, none, some 5, some 6]
  | 209 => [some 0, some 1, some 2, some 5, some 4, some 3, none, some 6]
  | 215 => [some 0, some 1, some 2, some 4, some 3, none, some 5, some 6]
  | 216 => [some 0, some 1, some 2, some 5, some 4, some 3, none, some 6]
  | 222 => [some 0, some 1, some 2, some 4, some 3, none, some 5, some 6]
  | 223 => [some 0, some 1, some 2, some 5, some 4, some 3, none, some 6]
  | 229 => [some 0, some 1, some 2, some 4, some 3, none, some 5, some 6]
  | 230 => [some 0, some 1, some 2, some 5, some 4, some 3, none, some 6]
  | 236 => [some 0, some 1, some 2, some 4, some 3, none, some 5, some 6]
  | 237 => [some 0, some 1, some 2, some 5, some 4, some 3, none, some 6]
  | 243 => [some 0, some 1, some 2, some 4, some 3, none, some 5, some 6]
  | 244 => [some 0, some 1, some 2, some 5, some 4, some 3, none, some 6]
  | 250 => [some 0, some 1, some 2, some 4, some 3, none, some 5, some 6]
  | 251 => [some 0, some 1, some 2, some 5, some 4, some 3, none, some 6]
  | 257 => [some 0, some 1, some 2, some 4, some 3, none, some 5, some 6]
  | 258 => [some 0, some 1, some 2, some 5, some 4, some 3, none, some 6]
  | 264 => [some 0, some 1, some 2, some 4, some 3, none, some 5, some 6]
  | 265 => [some 0, some 1, some 2, some 5, some 4, some 3, none, some 6]
  | 271 => [some 0, some 1, some 2, some 4, some 3, none, some 5, some 6]
  | 272 => [some 0, some 1, some 2, some 5, some 4, some 3, none, some 6]
  | 278 => [some 0, some 1, some 2, some 4, some 3, none, some 5, some 6]
  | 279 => [some 0, some 1, some 2, some 5, some 4, some 3, none, some 6]
  | 285 => [some 0, some 1, some 2, some 4, some 3, none, some 5, some 6]
  | 286 => [some 0, some 1, some 2, some 5, some 4, some 3, none, some 6]
  | 292 => [some 0, some 1, some 2, some 4, some 3, none, some 5, some 6]
  | 293 => [some 0, some 1, some 2, some 5, some 4, some 3, none, some 6]
  | 294 => [some 0, some 1, some 2, some 3, none, some 5, some 4, some 6]
  | 295 => [some 0, some 1, some 2, some 3, none, some 5, some 4, some 6]
  | 301 => [some 0, some 1, some 2, some 3, none, some 5, some 4, some 6]
  | 302 => [some 0, some 1, some 2, some 3, none, some 5, some 4, some 6]
  | 308 => [some 0, some 1, some 2, some 3, none, some 5, some 4, some 6]
  | 309 => [some 0, some 1, some 2, some 3, none, some 5, some 4, some 6]
  | 315 => [some 0, some 1, some 2, some 3, none, some 5, some 4, some 6]
  | 316 => [some 0, some 1, some 2, some 3, none, some 5, some 4, some 6]
  | 322 => [some 0, some 1, some 2, some 3, none, some 5, some 4, some 6]
  | 323 => [some 0, some 1, some 2, some 3, none, some 5, some 4, some 6]
  | 329 => [some 0, some 1, some 2, some 3, none, some 5, some 4, some 6]
  | 330 => [some 0, some 1, some 2, some 3, none, some 5, some 4, some 6]
  | 336 => [some 0, some 1, some 2, some 3, none, some 5, some 4, some 6]
  | 337 => [some 0, some 1, some 2, some 3, none, some 5, some 4, some 6]
  | 343 => [some 0, some 1, some 2, some 4, some 5, some 3, none, some 6]
  | 344 => [some 0, some 1, some 2, some 4, some 5, some 3, none, some 6]
  | 350 => [some 0, some 1, some 2, some 4, some 5, some 3, none, some 6]
  | 351 => [some 0, some 1, some 2, some 4, some 5, some 3, none, some 6]
  | 357 => [some 0, some 1, some 2, some 4, some 5, some 3, none, some 6]
  | 358 => [some 0, some 1, some 2, some 4, some 5, some 3, none, some 6]
  | 364 => [some 0, some 1, some 2, some 5, some 4, some 3, none, some 6]
  | 365 => [some 0, some 1, some 2, some 5, some 4, some 3, none, some 6]
  | 371 => [some 0, some 1, some 2, some 4, some 5, some 3, none, some 6]
  | 372 => [some 0, some 1, some 2, some 4, some 5, some 3, none, some 6]
  | 378 => [some 0, some 1, some 2, some 4, some 5, some 3, none, some 6]
  | 379 => [some 0, some 1, some 2, some 4, some 5, some 3, none, some 6]
  | 385 => [some 0, some 1, some 2, some 4, some 5, some 3, none, some 6]
  | 386 => [some 0, some 1, some 2, some 4, some 5, some 3, none, some 6]
  | 392 => [some 0, some 1, some 2, some 3, some 5, some 4, none, some 6]
  | 393 => [some 0, some 1, some 2, some 3, some 5, some 4, none, some 6]
  | 394 => [some 0, some 1, some 2, some 3, some 5, some 4, none, some 6]
  | 399 => [some 0, some 1, some 2, some 3, some 5, some 4, none, some 6]
  | 400 => [some 0, some 1, some 2, some 3, some 5, some 4, none, some 6]
  | 401 => [some 0, some 1, some 2, some 3, some 5, some 4, none, some 6]
  | 406 => [some 0, some 1, some 2, some 3, some 5, some 4, none, some 6]
  | 407 => [some 0, some 1, some 2, some 3, some 5, some 4, none, some 6]
  | 408 => [some 0, some 1, some 2, some 3, some 5, some 4, none, some 6]
  | 413 => [some 0, some 1, some 5, some 2, some 3, some 4, none, some 6]
  | 414 => [some 0, some 1, some 5, some 2, some 3, some 4, none, some 6]
  | 415 => [some 0, some 1, some 5, some 2, some 3, some 4, none, some 6]
  | 420 => [some 0, some 1, some 2, some 3, some 5, some 4, none, some 6]
  | 421 => [some 0, some 1, some 2, some 3, some 5, some 4, none, some 6]
  | 422 => [some 0, some 1, some 2, some 3, some 5, some 4, none, some 6]
  | 427 => [some 0, some 1, some 2, some 3, some 5, some 4, none, some 6]
  | 428 => [some 0, some 1, some 2, some 3, some 5, some 4, none, some 6]
  | 429 => [some 0, some 1, some 2, some 3, some 5, some 4, none, some 6]
  | 434 => [some 0, some 1, some 2, some 3, some 5, some 4, none, some 6]
  | 435 => [some 0, some 1, some 2, some 3, some 5, some 4, none, some 6]
  | 436 => [some 0, some 1, some 2, some 3, some 5, some 4, none, some 6]
  | 441 => [some 0, some 1, some 2, some 3, none, some 5, some 4, some 6]
  | 442 => [some 0, some 1, some 2, some 3, none, some 5, some 4, some 6]
  | 448 => [some 0, some 1, some 2, some 3, none, some 5, some 4, some 6]
  | 449 => [some 0, some 1, some 2, some 3, none, some 5, some 4, some 6]
  | 455 => [some 0, some 1, some 2, some 3, none, some 5, some 4, some 6]
  | 456 => [some 0, some 1, some 2, some 3, none, some 5, some 4, some 6]
  | 462 => [some 0, some 1, some 2, some 3, none, some 5, some 4, some 6]
  | 463 => [some 0, some 1, some 2, some 3, none, some 5, some 4, some 6]
  | 469 => [some 0, some 1, some 2, some 3, none, some 5, some 4, some 6]
  | 470 => [some 0, some 1, some 2, some 3, none, some 5, some 4, some 6]
  | 476 => [some 0, some 1, some 2, some 3, none, some 5, some 4, some 6]
  | 477 => [some 0, some 1, some 2, some 3, none, some 5, some 4, some 6]
  | 483 => [some 0, some 1, some 2, some 4, some 3, none, some 5, some 6]
  | 484 => [some 0, some 1, some 2, some 4, some 3, none, some 5, some 6]
  | 490 => [some 0, some 1, some 2, some 4, some 5, some 3, none, some 6]
  | 491 => [some 0, some 1, some 2, some 4, some 5, some 3, none, some 6]
  | 497 => [some 0, some 1, some 2, some 4, some 5, some 3, none, some 6]
  | 498 => [some 0, some 1, some 2, some 4, some 5, some 3, none, some 6]
  | 504 => [some 0, some 1, some 2, some 5, some 4, some 3, none, some 6]
  | 505 => [some 0, some 1, some 2, some 5, some 4, some 3, none, some 6]
  | 511 => [some 0, some 1, some 2, some 4, some 5, some 3, none, some 6]
  | 512 => [some 0, some 1, some 2, some 4, some 5, some 3, none, some 6]
  | 518 => [some 0, some 1, some 2, some 4, some 5, some 3, none, some 6]
  | 519 => [some 0, some 1, some 2, some 4, some 5, some 3, none, some 6]
  | 525 => [some 0, some 1, some 2, some 4, some 5, some 3, none, some 6]
  | 526 => [some 0, some 1, some 2, some 4, some 5, some 3, none, some 6]
  | 532 => [some 0, some 1, some 2, some 4, some 5, some 3, none, some 6]
  | 533 => [some 0, some 1, some 2, some 4, some 5, some 3, none, some 6]
  | 539 => [some 0, some 1, some 2, some 3, some 5, some 4, none, some 6]
  | 540 => [some 0, some 1, some 2, some 3, some 5, some 4, none, some 6]
  | 541 => [some 0, some 1, some 2, some 3, some 5, some 4, none, some 6]
  | 546 => [some 0, some 1, some 2, some 3, some 5, some 4, none, some 6]
  | 547 => [some 0, some 1, some 2, some 3, some 5, some 4, none, some 6]
  | 548 => [some 0, some 1, some 2, some 3, some 5, some 4, none, some 6]
  | 553 => [some 0, some 1, some 2, some 3, some 5, some 4, none, some 6]
  | 554 => [some 0, some 1, some 2, some 3, some 5, some 4, none, some 6]
  | 555 => [some 0, some 1, some 2, some 3, some 5, some 4, none, some 6]
  | 560 => [some 0, some 1, some 2, some 3, some 5, some 4, none, some 6]
  | 561 => [some 0, some 1, some 2, some 3, some 5, some 4, none, some 6]
  | 562 => [some 0, some 1, some 2, some 3, some 5, some 4, none, some 6]
  | 567 => [some 0, some 1, some 2, some 3, some 5, some 4, none, some 6]
  | 568 => [some 0, some 1, some 2, some 3, some 5, some 4, none, some 6]
  | 569 => [some 0, some 1, some 2, some 3, some 5, some 4, none, some 6]
  | 574 => [some 0, some 1, some 2, some 3, some 5, some 4, none, some 6]
  | 575 => [some 0, some 1, some 2, some 3, some 5, some 4, none, some 6]
  | 576 => [some 0, some 1, some 2, some 3, some 5, some 4, none, some 6]
  | 581 => [some 0, some 1, some 2, some 3, some 5, some 4, none, some 6]
  | 582 => [some 0, some 1, some 2, some 3, some 5, some 4, none, some 6]
  | 583 => [some 0, some 1, some 2, some 3, some 5, some 4, none, some 6]
  | _ => []

private def atIndex (xs : List (Option (Fin 7))) (i : Nat) : Option (Fin 7) := xs[i]?.getD none

private def fits (full less missed i j k : Fin 7) (xs : List (Option (Fin 7))) : Prop :=
  xs.length=8 ∧ xs.Nodup ∧ atIndex xs 0=some 0 ∧ atIndex xs 7=some 6 ∧
    ∀ r : Fin 7,allowed full less missed i j k (atIndex xs r.val) (atIndex xs (r.val+1))

private instance (f l m i j k : Fin 7) (xs : List (Option (Fin 7))) :
    Decidable (fits f l m i j k xs) := by unfold fits;infer_instance

private theorem checked : ∀ (right rotated : Bool) (pair : Fin 3) (missed k : Fin 7),
    Third (leftAttach right pair) (rightAttach right pair) k →
      fits (firstCenter right rotated) (secondCenter right rotated) missed (leftAttach right pair)
        (rightAttach right pair) k (orders (code right rotated pair missed k)) := by decide +kernel

theorem choose {h : Nat} (side : h=0 ∨ h=3) {full less missed i j k : Fin 7}
    (centers : (full.val=h+1 ∧ less.val=h+2) ∨ (full.val=h+2 ∧ less.val=h+1))
    (pairRange : h ≤ i.val ∧ i.val+1<j.val ∧ j.val≤h+3) (third : Third i j k) :
    ∃ f : Fin 8→Option (Fin 7), Function.Injective f ∧ f 0=some 0 ∧ f 7=some 6 ∧
      ∀ r : Fin 7,allowed full less missed i j k (f r.castSucc) (f r.succ) := by
  let right := decide (h=3)
  have hEq : base right=h := by
    rcases side with h0|h3
    · simp [right,base,h0]
    simp [right,base,h3]
  let rotated := decide (full.val=h+2)
  have fullEq : firstCenter right rotated=full := by
    apply Fin.ext
    change base right+(if rotated then 2 else 1)=full.val
    rw [hEq]
    rcases centers with ⟨a,b⟩|⟨a,b⟩
    · have no : full.val≠h+2 := by omega
      simp [rotated,no,a]
    simp [rotated,a]
  have lessEq : secondCenter right rotated=less := by
    apply Fin.ext
    change base right+(if rotated then 1 else 2)=less.val
    rw [hEq]
    rcases centers with ⟨a,b⟩|⟨a,b⟩
    · have no : full.val≠h+2 := by omega
      simp [rotated,no,b]
    simp [rotated,a,b]
  let pair : Fin 3 := if i.val=h then if j.val=h+2 then 0 else 1 else 2
  have iEq : leftAttach right pair=i := by
    apply Fin.ext
    change base right+(if pair=2 then 1 else 0)=i.val
    rw [hEq]
    by_cases same : i.val=h
    · by_cases last : j.val=h+2 <;> simp [pair,same,last]
    have next : i.val=h+1 := by omega
    simp [pair,same,next]
  have jEq : rightAttach right pair=j := by
    apply Fin.ext
    change base right+(if pair=0 then 2 else 3)=j.val
    rw [hEq]
    by_cases same : i.val=h
    · by_cases last : j.val=h+2
      · simp [pair,same,last]
      have next : j.val=h+3 := by omega
      simp [pair,same,last,next]
    have next : j.val=h+3 := by omega
    simp [pair,same,next]
  let route := orders (code right rotated pair missed k)
  obtain ⟨sz,nod,start,finish,steps⟩ :
      fits full less missed i j k route := by
    have proof := checked right rotated pair missed k (by simpa only [iEq,jEq] using third)
    simpa only [fullEq,lessEq,iEq,jEq] using proof
  let f (t : Fin 8) := atIndex route t.val
  have injective : Function.Injective f := by
    intro a b same
    have aFits : a.val<route.length := by have stock:=a.isLt;omega
    have bFits : b.val<route.length := by have stock:=b.isLt;omega
    apply Fin.ext
    apply nod.eq_of_getElem_eq aFits bFits
    simpa only [f,atIndex,getElem?_pos route a.val aFits,
      getElem?_pos route b.val bFits,Option.getD_some] using same
  exact ⟨f,injective,start,finish,steps⟩

#print axioms choose
end Erdos556External.Odd37ThreeContactsOrder

module Puzzle.AoT14 where
open import Sym.Sum
open import Sym.Id
open import Agda.Primitive
open import Sym.Void

data Bool : Set where
  true : Bool
  false : Bool

not : Bool -> Bool
not true = false
not false = true

NoConf-Bool : Bool -> Bool -> Set 
NoConf-Bool true true = Top
NoConf-Bool false false = Top
NoConf-Bool _ _ = Void

noConf-Bool : {x y : Bool} -> Id x y -> NoConf-Bool x y
noConf-Bool {true} (refl .true) = top
noConf-Bool {false} (refl .false) = top
_≢_ : ∀ {ℓ} {S : Set ℓ} (a b : S) -> Set ℓ
a ≢ b = ¬ Id a b
infix 6 _≢_

not-≢ : {x : Bool} -> x ≢ not x
not-≢ {true} (prf) = noConf-Bool prf

¬-funext : ∀ {ℓ ℓ'} {A : Set ℓ}->{B : Set ℓ'} -> (f g : (A -> B)) -> (a : A) -> f a ≢ g a -> f ≢ g
¬-funext {ℓ} {A} {B} f g a fa≢ga (refl .f) = fa≢ga refl'


-- https://x.com/typememetics/status/2132301045800034426
puzzle 
  :  ∀ {ℓ} {A : Set ℓ}
  -> (f : A -> (A -> Bool))
  -> Σ (A -> Bool) (λ { g -> ((a : A) -> Id g (f a) -> Void) }) 
puzzle {ℓ} {A} f =
  let g  = (λ { a → not (f a a) })
  in g , λ { a x≡faa → ¬-funext (f a) g a not-≢ (sym x≡faa)}
 

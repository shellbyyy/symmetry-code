module Sym.Equiv where
-- module for chapter 2.9 Equivalences

open import Sym.Sum
open import Sym.Id
open import Agda.Primitive

-- definition 2.9.1
module _
  where
    -- meant as isContr(X) = Sum (c : X) ((x : X) -> (c ＝ x))
    isContr : ∀ {l} (X : Set l) -> Set l
    isContr X = Σ X (λ c → (x : X) -> (c ＝ x))

module _
  where
    --FIXME: weird warning because of instance argument? how to use -> possible?
    singleton : ∀ {l} (X : Set l) -> (a : X) -> Set l
    singleton X a = Σ X (λ x → (a ＝ x))

-- lemma 2.9.2
module _
  where
    it : ∀ {l} (X : Set l) -> (a : X) -> isContr(singleton X a)
    it X a = (a , refl a) , (λ {(x , refl a) → refl'})

-- lemma 2.9.3
module _
  where
    preImage : ∀ {l} {X : Set l} -> {Y : Set l} -> (f : X -> Y) -> (y : Y) -> Set l
    preImage {l} {X} f y = Σ X (λ x -> (y ＝ (f x)))

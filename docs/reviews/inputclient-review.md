# A review of the client fed from outside, `spikes/inputclient`

Given by the owner on 2026-12-25, from the owner's collaborator, a
language model. It is here word for word, but for its links, which
named places on the owner's machine and now name the same files in the
repository. This head is the assistant's.

- **What it is about.** The three things of
  [For the owner to read](../../spikes/inputclient/README.md#L73): the
  client, the contract for `next`, and the model of `next`.
- **Its facts were checked by the assistant** against the files and
  are so: the room of 4096 bytes and the loop of `adler32.c` that
  begins at 5552; `n / 5552 = 0` in the proof; that the contract of
  `take` says only that some bytes of the returned length are there;
  and what `a_semantics_exists` says.
- **Not run by the assistant:** the reviewer's proof that a function
  which always answers -1 meets the model and CompCert's ten
  properties. It follows from the model as it is written: the model
  allows any answer from -1 to 255 and asks for none.
- **The owner adopted its five recommendations the same day:** "Yes,
  adopt all five". What was done is in the spike's README, under
  [The owner's answer](../../spikes/inputclient/README.md#the-owners-answer).

---

I read [For the owner to read](../../spikes/inputclient/README.md#L73) and checked the corresponding C, Rocq definitions and execution theorem statements.

**I recommend accepting all three items for this spike, with qualifications about what has actually been established.** I found no defect in the client or its contracts.

## 1. The client — accept

[The C client](../../spikes/inputclient/input.c) is a good design for its purpose.

- It accommodates empty input, every byte value and a completely full buffer.
- It terminates even if the input source supplies bytes indefinitely.
- It separates input acquisition from the function being verified.

Reading one byte per call is a reasonable accommodation of CompCert's external-call semantics. I would retain it.

One limitation deserves more prominence. The 4,096-byte capacity excludes the principal `NMAX` loop in [adler32.c](../../upstream/zlib/adler32.c#L96), which begins at 5,552 bytes.

I would eventually increase the capacity to **at least 11,105 bytes**, exercising two complete `NMAX` iterations and a remainder. This requires changing the proof, since [InputTicked.v](../../spikes/inputclient/InputTicked.v#L267) explicitly relies on `n / 5552 = 0`.

## 2. The contract for `next` — accept

[The contract](../../spikes/inputclient/NextModel.v#L34) promises exactly what this client needs.

The range −1 through 255 is appropriate. I would define −1 explicitly as the project's end-of-input convention. Any eventual adapter to a real input facility should normalize its end and error indications accordingly.

There is no need to introduce input history, position or ordering into this contract for the present termination proof.

## 3. The model of `next` — accept with an important qualification

[The model](../../spikes/inputclient/NextModel.v#L25) is suitable for an abstract input source whose state lies outside CompCert's modeled memory. Its requirement that memory remain unchanged is strong, clearly stated and defensible for that purpose.

However, I would qualify the README's answer that the program stands for every input.

**I independently proved in Rocq that an external function which always returns −1 and leaves memory unchanged satisfies both this model and all ten CompCert external-call properties.**

That is a useful distinction between three claims:

| Claim | Established? |
|---|---|
| Every execution permitted by the assumed input source terminates within the bound | Yes, conditionally |
| There exists an external-call relation permitting every individual byte and end-of-input | Yes |
| For every byte sequence of length at most 4,096, there exists an execution that reads precisely that sequence under all the theorem's hypotheses | Not established by the stated theorems |

The second result, [a_semantics_exists](../../spikes/inputclient/NextCanHold.v#L108), is valuable. The third would make the input coverage claim considerably stronger.

There is a related limitation in [take_ticked_spec](../../spikes/inputclient/InputTicked.v#L116). It establishes that the destination contains some sequence of bytes of the returned length. It does not relate that sequence explicitly to the external input events. That is sufficient for termination. A future functional correctness claim will need that relationship.

## My recommendation to the owner

I would record the following decisions:

1. Accept the client, contract and model as written for this spike.
2. Adopt this general approach for future clients taking bounded external input.
3. Qualify the claim about every possible input until an execution-level input coverage theorem is available.
4. Require future functional correctness claims to relate the input received to the output produced.
5. Leave the two unwitnessed foundational hypotheses explicitly open.

The principal achievement here is substantial. The project has moved from proving termination for a client containing particular predetermined inputs to proving a uniform execution bound for a client whose input values are unconstrained within the stated interface. I would preserve that achievement while being precise about its scope.

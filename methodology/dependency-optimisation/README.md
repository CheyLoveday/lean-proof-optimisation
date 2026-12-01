# Attribute and measure declaration dependencies

Fix the correctness and implementation roots. Direct edges from each declaration to its dependencies. For a candidate substitution at `g`, deleting `g` identifies all declarations dominated by `g` in the rooted graph. Exclude the implementation's protected closure when assessing a proof-only change.

The actual replacement can restore some of the structurally removable nodes and introduce other nodes. Report both differences and inspect shared content if identity matters. Measuring the serialised export adds information because a change in declarations can change the shared encoding. [Formal definition and graph counts](../../docs/METHODOLOGY.md)

The Permanent case retains source, original and replacement certificates, receipt counts and the historical implementation identity evidence per variant. Its export results leave checker time and computational replay unmeasured. [Permanent case](../../findings/permanent.md)

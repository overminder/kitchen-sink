splash serve \
  --model mrfakename/Muse-Glimmer-1.5-30B-abliterated-GGUF:INT4-Q4_K \
  --served-model-name dense-q4 \
  --max-context 256K \
  --max-concurrent-requests 4 \
  --activations auto \
  --host 0.0.0.0 \
  --port 18080 \
  --kv-format int8 --persistent-cache --max-cache-disk 64G --cache-history-spacing 8K
